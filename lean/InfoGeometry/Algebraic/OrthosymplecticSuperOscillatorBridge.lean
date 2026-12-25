/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
import InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixAlgebra
import InfoGeometry.Algebra.Cl11OSp12
import InfoGeometry.Algebraic.QLambdaScaledModeAndSupercharge

set_option autoImplicit false

/-!
# Orthosymplectic Structure, Super Heisenberg Oscillators, and `osp(2N|2M)` SUSY QM

Formalizes Sections 2, 3, 4, and Appendices A–B of L. B. Drissi & E. H. Saidi,
*"From orthosymplectic structure to super topological matter"* (*Nucl. Phys. B* 989, 2023, 116128),
connecting without duplication to:
- `InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT` (contrasting orthosymplectic $J^2 = -I$ vs
  para-complex $K^2 = +I$);
- `InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge` (complex-structure commutation and
  Krein/orthosymplectic metric preservation);
- `InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian` (`OSpMat`, `IsOSpEven`,
  `IsOSpOdd`, `superBracket`);
- `InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixAlgebra` (`SuperCommRing`, `Grassmann2`);
- `InfoGeometry.Algebra.Cl11OSp12` & `InfoGeometry.Algebraic.QLambdaScaledModeAndSupercharge`
  (generalizing from scalar/singlet ladders to `SuperHeisenbergSurface M N A`, Bogoliubov-mixed
  `osp(2N|2M)` supercharges, and an infinite-dimensional algebraic Fock witness).

## Key Formalized Corrections to Literature Claims
1. **Eq. (2.10) `J Jᵀ = I` restriction**: Proved for the canonical triplet `g = G = I`, and
   refuted for compatible non-canonical triplets via `g = diag(2, 1/2)`.
2. **Eq. (4.10) sign**: Proved `[S₀, F^q_p] = +(p/2) F^q_p` (not `-p/2`).
3. **Eq. (4.12) & literal Eq. (8.17) Casimir countermodels**: Proved `[S₀² - J₀², F⁺₋] ≠ 0` and
   `[S₀, C₂_PDF] ≠ 0` on the concrete Fock witness, alongside the **corrected Casimir**
   `C2_corr` proved to commute with all 8 generators of `osp(2|2)`.
4. **Literal Eq. (8.23) vs corrected anomaly-free `N=2` super-Virasoro**: Proved literal Eq. (8.23)
   fails Eq. (8.24) and proved the exact corrected isomorphism across all `N=2` super-Virasoro
   NS brackets (`m, n ∈ {-1, 0, 1}`, `r, s ∈ {-1/2, +1/2}`).
-/

namespace InfoGeometry.Algebraic.OrthosymplecticSuperOscillatorBridge

open scoped BigOperators TensorProduct
open Matrix
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
open InfoGeometry.SuperGrassmannian
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

/-! ## Section 1: Orthosymplectic Triplets `(g, ω, J)` & Duals `(G, Ω, Jᵀ)` (Paper Sec 2) -/

/-- An orthosymplectic triplet `(g, ω, J)` and its inverse dual `(G, Ω, Jᵀ)` on `Fin N ⊕ Fin N`
over a commutative ring `R`, with explicit compatibility `J² = -1` (equivalent to `Ω g = -G ω`). -/
structure OrthosymplecticTriplet (N : ℕ) (R : Type*) [CommRing R] where
  g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R
  G : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R
  ω : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R
  Ω : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R
  J : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R
  g_symm : gᵀ = g
  ω_skew : ωᵀ = -ω
  g_mul_G : g * G = 1
  G_mul_g : G * g = 1
  ω_mul_Ω : ω * Ω = 1
  Ω_mul_ω : Ω * ω = 1
  J_def : J = Ω * g
  J_sq : J * J = -1

section TripletTheorems

variable {N : ℕ} {R : Type*} [CommRing R]

theorem OrthosymplecticTriplet.G_symm (T : OrthosymplecticTriplet N R) : T.Gᵀ = T.G := by
  calc T.Gᵀ
      = T.Gᵀ * (T.g * T.G) := by rw [T.g_mul_G, Matrix.mul_one]
    _ = (T.Gᵀ * T.gᵀ) * T.G := by rw [T.g_symm, Matrix.mul_assoc]
    _ = (T.g * T.G)ᵀ * T.G := by rw [← Matrix.transpose_mul]
    _ = T.G := by rw [T.g_mul_G, Matrix.transpose_one, Matrix.one_mul]

theorem OrthosymplecticTriplet.Ω_skew (T : OrthosymplecticTriplet N R) : T.Ωᵀ = -T.Ω := by
  calc T.Ωᵀ
      = T.Ωᵀ * (T.ω * T.Ω) := by rw [T.ω_mul_Ω, Matrix.mul_one]
    _ = T.Ωᵀ * (-(T.ωᵀ)) * T.Ω := by rw [T.ω_skew, neg_neg, Matrix.mul_assoc]
    _ = -(T.Ωᵀ * T.ωᵀ) * T.Ω := by simp only [Matrix.mul_neg, Matrix.neg_mul]
    _ = -(T.ω * T.Ω)ᵀ * T.Ω := by rw [← Matrix.transpose_mul]
    _ = -T.Ω := by rw [T.ω_mul_Ω, Matrix.transpose_one, Matrix.neg_mul, Matrix.one_mul]

/-- Dual complex structure identity `Jᵀ = -g * Ω` (Eq. 2.11). -/
theorem OrthosymplecticTriplet.J_transpose_eq (T : OrthosymplecticTriplet N R) :
    T.Jᵀ = -(T.g * T.Ω) := by
  rw [T.J_def, Matrix.transpose_mul, T.g_symm, T.Ω_skew, Matrix.mul_neg]

/-- Compatibility identity `J = -G * ω`, equivalently `Ω * g = -G * ω` (Eq. 2.11). -/
theorem OrthosymplecticTriplet.J_eq_neg_G_mul_ω (T : OrthosymplecticTriplet N R) :
    T.J = -(T.G * T.ω) := by
  have hprod : (T.G * T.ω) * T.J = 1 := by
    calc (T.G * T.ω) * T.J
        = T.G * (T.ω * T.Ω) * T.g := by rw [T.J_def]; simp only [Matrix.mul_assoc]
      _ = T.G * T.g := by rw [T.ω_mul_Ω, Matrix.mul_one]
      _ = 1 := T.G_mul_g
  calc T.J
      = 1 * T.J := (Matrix.one_mul _).symm
    _ = ((T.G * T.ω) * T.J) * T.J := by rw [hprod]
    _ = (T.G * T.ω) * (T.J * T.J) := by simp only [Matrix.mul_assoc]
    _ = (T.G * T.ω) * (-1) := by rw [T.J_sq]
    _ = -(T.G * T.ω) := by simp only [Matrix.mul_neg, Matrix.mul_one]

theorem OrthosymplecticTriplet.Ω_eq_J_mul_G (T : OrthosymplecticTriplet N R) :
    T.Ω = T.J * T.G := by
  calc T.Ω = T.Ω * (T.g * T.G) := by rw [T.g_mul_G, Matrix.mul_one]
    _ = (T.Ω * T.g) * T.G := by simp only [Matrix.mul_assoc]
    _ = T.J * T.G := by rw [← T.J_def]

theorem OrthosymplecticTriplet.Ω_eq_neg_G_mul_Jt (T : OrthosymplecticTriplet N R) :
    T.Ω = -(T.G * T.Jᵀ) := by
  rw [T.J_transpose_eq, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, T.G_mul_g, Matrix.one_mul]

theorem OrthosymplecticTriplet.G_eq_neg_J_mul_Ω (T : OrthosymplecticTriplet N R) :
    T.G = -(T.J * T.Ω) := by
  rw [T.J_eq_neg_G_mul_ω, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, T.ω_mul_Ω, Matrix.mul_one]

theorem OrthosymplecticTriplet.G_eq_Ω_mul_Jt (T : OrthosymplecticTriplet N R) :
    T.G = T.Ω * T.Jᵀ := by
  rw [T.J_transpose_eq, Matrix.mul_neg, ← Matrix.mul_assoc, ← T.J_def, ← T.G_eq_neg_J_mul_Ω]

/-- Triple intersection identity `ω * J * G = 1` (Eq. 2.13). -/
theorem OrthosymplecticTriplet.triple_intersection (T : OrthosymplecticTriplet N R) :
    T.ω * T.J * T.G = 1 := by
  rw [Matrix.mul_assoc, ← T.Ω_eq_J_mul_G, T.ω_mul_Ω]

/-- Complex-structure inverse identity `J * (-J) = 1` (Eq. 2.12). -/
theorem OrthosymplecticTriplet.J_mul_neg_J (T : OrthosymplecticTriplet N R) :
    T.J * (-T.J) = 1 := by
  rw [Matrix.mul_neg, T.J_sq, neg_neg]

/-- Compatibility Eq. (2.14): `J * G * Jᵀ = G`, `J * Ω * Jᵀ = Ω`, `Jᵀ * g * J = g`, `Jᵀ * ω * J = ω`. -/
theorem OrthosymplecticTriplet.compat_214 (T : OrthosymplecticTriplet N R) :
    T.J * T.G * T.Jᵀ = T.G ∧
    T.J * T.Ω * T.Jᵀ = T.Ω ∧
    T.Jᵀ * T.g * T.J = T.g ∧
    T.Jᵀ * T.ω * T.J = T.ω := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← T.Ω_eq_J_mul_G, ← T.G_eq_Ω_mul_Jt]
  · calc T.J * T.Ω * T.Jᵀ
        = (T.J * T.Ω) * T.Jᵀ := rfl
      _ = (-T.G) * T.Jᵀ := by
          have hG : T.J * T.Ω = -T.G := by rw [T.G_eq_neg_J_mul_Ω, neg_neg]
          rw [hG]
      _ = -(T.G * T.Jᵀ) := Matrix.neg_mul _ _
      _ = T.Ω := T.Ω_eq_neg_G_mul_Jt.symm
  · calc T.Jᵀ * T.g * T.J
        = -(T.g * T.Ω) * T.g * T.J := by rw [T.J_transpose_eq]
      _ = -(T.g * (T.Ω * T.g) * T.J) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(T.g * (T.J * T.J)) := by rw [← T.J_def, Matrix.mul_assoc]
      _ = T.g := by rw [T.J_sq, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  · calc T.Jᵀ * T.ω * T.J
        = -(T.g * T.Ω) * T.ω * T.J := by rw [T.J_transpose_eq]
      _ = -(T.g * (T.Ω * T.ω) * T.J) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(T.g * T.J) := by rw [T.Ω_mul_ω, Matrix.mul_one]
      _ = -(T.g * (-(T.G * T.ω))) := by rw [T.J_eq_neg_G_mul_ω]
      _ = (T.g * T.G) * T.ω := by simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = T.ω := by rw [T.g_mul_G, Matrix.one_mul]

/-- Canonical orthosymplectic triplet `g = G = I`, `J = Ω = [[0, I], [-I, 0]]`, `ω = -Ω` (Sec 2.1.2). -/
def canonicalOrthosymplecticTriplet (N : ℕ) (R : Type*) [CommRing R] :
    OrthosymplecticTriplet N R where
  g := 1
  G := 1
  ω := -(ospSympForm N R)
  Ω := ospSympForm N R
  J := ospSympForm N R
  g_symm := Matrix.transpose_one
  ω_skew := by rw [Matrix.transpose_neg, ospSympForm_transpose, neg_neg]
  g_mul_G := Matrix.mul_one 1
  G_mul_g := Matrix.mul_one 1
  ω_mul_Ω := by rw [Matrix.neg_mul, ospSympForm_sq, neg_neg]
  Ω_mul_ω := by rw [Matrix.mul_neg, ospSympForm_sq, neg_neg]
  J_def := (Matrix.mul_one _).symm
  J_sq := ospSympForm_sq N R

/-- In the canonical triplet (`g = G = 1`), `J * Jᵀ = 1` holds (Eq. 2.10). -/
theorem canonicalOrthosymplecticTriplet_J_mul_Jt (N : ℕ) (R : Type*) [CommRing R] :
    (canonicalOrthosymplecticTriplet N R).J * (canonicalOrthosymplecticTriplet N R).Jᵀ = 1 := by
  change ospSympForm N R * (ospSympForm N R)ᵀ = 1
  rw [ospSympForm_transpose, Matrix.mul_neg, ospSympForm_sq, neg_neg]

/-- Link to `ParaKahlerMaurerCartanQGT`: any orthosymplectic complex structure `J² = -1` defines a
linear map whose square is `-id`, strictly incompatible with a `ParaComplexStructure` (`K² = +id`)
over `ℂ` whenever the carrier is nontrivial. -/
theorem orthosymplectic_J_incompatible_with_paraComplex
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (K : ParaComplexStructure ℂ V) (h_neg : K.K.comp K.K = -LinearMap.id) : False := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 := LinearMap.congr_fun K.K_sq v
  have h2 := LinearMap.congr_fun h_neg v
  simp only [LinearMap.id_apply, LinearMap.neg_apply] at h1 h2
  have hv_eq : v = -v := h1.symm.trans h2
  have hsum : v + v = 0 := by
    calc v + v = v + (-v) := by rw [← hv_eq]
      _ = 0 := add_neg_cancel v
  have h2v : (2 : ℂ) • v = 0 := by rw [two_smul, hsum]
  exact hv ((smul_eq_zero.mp h2v).resolve_left (by norm_num))

/-- Connection to `SuperGrassmannianKreinCayleyBridge`: if a Cayley generator `Ωc` commutes with
`T.J` (`[T.J, Ωc] = 0`), its Cayley transform `cayley Ωc inv1pΩc = (1 - Ωc) * inv1pΩc` preserves `T.J`. -/
theorem triplet_J_preserved_by_cayley
    {Ωc inv1pΩc : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R}
    (T : OrthosymplecticTriplet N R)
    (hJΩ : T.J * Ωc = Ωc * T.J)
    (hL : inv1pΩc * (1 + Ωc) = 1) (hR : (1 + Ωc) * inv1pΩc = 1) :
    T.J * cayley Ωc inv1pΩc = cayley Ωc inv1pΩc * T.J := by
  have hJ_inv : inv1pΩc * T.J = T.J * inv1pΩc := by
    have h1 : T.J * (1 + Ωc) = (1 + Ωc) * T.J := by
      calc T.J * (1 + Ωc) = T.J + T.J * Ωc := by noncomm_ring
        _ = T.J + Ωc * T.J := by rw [hJΩ]
        _ = (1 + Ωc) * T.J := by noncomm_ring
    calc inv1pΩc * T.J
        = inv1pΩc * T.J * ((1 + Ωc) * inv1pΩc) := by rw [hR, mul_one]
      _ = inv1pΩc * (T.J * (1 + Ωc)) * inv1pΩc := by noncomm_ring
      _ = inv1pΩc * ((1 + Ωc) * T.J) * inv1pΩc := by rw [h1]
      _ = (inv1pΩc * (1 + Ωc)) * T.J * inv1pΩc := by noncomm_ring
      _ = T.J * inv1pΩc := by rw [hL, one_mul]
  unfold cayley
  calc T.J * ((1 - Ωc) * inv1pΩc)
      = (T.J - T.J * Ωc) * inv1pΩc := by noncomm_ring
    _ = (T.J - Ωc * T.J) * inv1pΩc := by rw [hJΩ]
    _ = (1 - Ωc) * (T.J * inv1pΩc) := by noncomm_ring
    _ = (1 - Ωc) * (inv1pΩc * T.J) := by rw [← hJ_inv]
    _ = ((1 - Ωc) * inv1pΩc) * T.J := by noncomm_ring

/-- Symplectic quadratic vanishing `ξᵀ ω ξ = 0` for commuting vectors (Eq. 2.28). -/
theorem symplectic_quad_eq_zero_of_comm
    (ω : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R) (hω : ωᵀ = -ω)
    (ξ : Fin N ⊕ Fin N → R) (h2 : ∀ x : R, x + x = 0 → x = 0) :
    dotProduct ξ (ω *ᵥ ξ) = 0 := by
  have hflip : ∀ i j, ξ i * (ω i j * ξ j) = -(ξ j * (ω j i * ξ i)) := by
    intro i j
    have h := congrArg (fun M : Matrix _ _ R => M j i) hω
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    have hij : ω j i = -ω i j := by
      rw [← neg_neg (ω j i), ← h]
    rw [hij]
    ring
  have hsum : dotProduct ξ (ω *ᵥ ξ) = -dotProduct ξ (ω *ᵥ ξ) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc ∑ i, ∑ j, ξ i * (ω i j * ξ j)
        = ∑ i, ∑ j, -(ξ j * (ω j i * ξ i)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hflip i j
      _ = -∑ j, ∑ i, ξ j * (ω j i * ξ i) := by
          simp_rw [Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
  exact h2 _ (eq_neg_iff_add_eq_zero.mp hsum)

/-- Orthogonal quadratic vanishing `λᵀ g λ = 0` for anticommuting `SuperCommRing.IsOdd` vectors
(Eq. 2.38), connected to `OrthosymplecticSupermatrixAlgebra.SuperCommRing`. -/
theorem orthogonal_odd_quad_eq_zero
    {S : Type*} [SuperCommRing S]
    (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) S)
    (hg_symm : gᵀ = g) (hg_even : ∀ i j, SuperCommRing.IsEven (g i j))
    (h2 : ∀ x : S, x + x = 0 → x = 0)
    (lam : Fin N ⊕ Fin N → S) (hlam : ∀ i, SuperCommRing.IsOdd (lam i)) :
    (∑ i, ∑ j, lam i * (g i j * lam j)) = 0 := by
  have hflip : ∀ i j, lam i * (g i j * lam j) = -(lam j * (g j i * lam i)) := by
    intro i j
    have hgji : g j i = g i j := by
      have h := congrArg (fun M : Matrix _ _ S => M j i) hg_symm
      simpa using h.symm
    calc lam i * (g i j * lam j)
        = lam i * (lam j * g i j) := by rw [SuperCommRing.even_comm (hg_even i j)]
      _ = (lam i * lam j) * g i j := by rw [mul_assoc]
      _ = (-(lam j * lam i)) * g i j := by rw [SuperCommRing.odd_anticomm (hlam i) (hlam j)]
      _ = -(lam j * (lam i * g i j)) := by rw [neg_mul, mul_assoc]
      _ = -(lam j * (g i j * lam i)) := by rw [SuperCommRing.even_comm (hg_even i j)]
      _ = -(lam j * (g j i * lam i)) := by rw [hgji]
  have hsum_neg : (∑ i, ∑ j, lam i * (g i j * lam j)) =
      -(∑ i, ∑ j, lam i * (g i j * lam j)) := by
    calc (∑ i, ∑ j, lam i * (g i j * lam j))
        = ∑ i, ∑ j, -(lam j * (g j i * lam i)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hflip i j
      _ = -(∑ i, ∑ j, lam j * (g j i * lam i)) := by
          simp only [Finset.sum_neg_distrib]
      _ = -(∑ j, ∑ i, lam j * (g j i * lam i)) := by rw [Finset.sum_comm]
  exact h2 _ (eq_neg_iff_add_eq_zero.mp hsum_neg)

/-- Chiral projectors `P± = (1/2) • (1 ± I • J)` (Eq. 2.18) over `ℂ`. -/
noncomputable def chiralProjPlus {N : ℕ} (T : OrthosymplecticTriplet N ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  ((1 / 2 : ℂ)) • (1 + Complex.I • T.J)

noncomputable def chiralProjMinus {N : ℕ} (T : OrthosymplecticTriplet N ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  ((1 / 2 : ℂ)) • (1 - Complex.I • T.J)

theorem chiralProj_properties {N : ℕ} (T : OrthosymplecticTriplet N ℂ) :
    chiralProjPlus T * chiralProjPlus T = chiralProjPlus T ∧
    chiralProjMinus T * chiralProjMinus T = chiralProjMinus T ∧
    chiralProjPlus T + chiralProjMinus T = 1 ∧
    chiralProjPlus T * chiralProjMinus T = 0 := by
  have hIJ : (Complex.I • T.J) * (Complex.I • T.J) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, T.J_sq, neg_one_smul, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold chiralProjPlus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, hIJ]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    ring
  · unfold chiralProjMinus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hIJ]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    ring
  · unfold chiralProjPlus chiralProjMinus
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    ring
  · unfold chiralProjPlus chiralProjMinus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_sub, hIJ]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      Matrix.one_apply, smul_eq_mul]
    ring

/-- **Countermodel to General Eq. (2.10) `J Jᵀ = I`**:
For `N = 1` over `ℚ`, `g = diag(2, 1/2)` and `ω = [[0, -1], [1, 0]]` form a valid compatible
`OrthosymplecticTriplet` (`J² = -1`), yet `J * Jᵀ = diag(1/4, 4) ≠ 1`. -/
def nonCanonicalTripletQ : OrthosymplecticTriplet 1 ℚ where
  g := Matrix.fromBlocks ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) 0 0 ((1 / 2 : ℚ) • 1)
  G := Matrix.fromBlocks ((1 / 2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) 0 0 ((2 : ℚ) • 1)
  ω := -(ospSympForm 1 ℚ)
  Ω := ospSympForm 1 ℚ
  J := ospSympForm 1 ℚ *
    Matrix.fromBlocks ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) 0 0 ((1 / 2 : ℚ) • 1)
  g_symm := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Matrix.fromBlocks]
  ω_skew := by rw [Matrix.transpose_neg, ospSympForm_transpose, neg_neg]
  g_mul_G := by
    rw [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromBlocks]
  G_mul_g := by
    rw [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromBlocks]
  ω_mul_Ω := by rw [Matrix.neg_mul, ospSympForm_sq, neg_neg]
  Ω_mul_ω := by rw [Matrix.mul_neg, ospSympForm_sq, neg_neg]
  J_def := rfl
  J_sq := by
    unfold ospSympForm
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromBlocks]

theorem nonCanonicalTripletQ_J_mul_Jt_ne_one :
    nonCanonicalTripletQ.J * nonCanonicalTripletQ.Jᵀ ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ => M (.inl 0) (.inl 0)) h
  simp [nonCanonicalTripletQ, ospSympForm, Matrix.mul_apply, Fintype.sum_sum_type] at h00
  norm_num at h00

/-- T16 non-commutativity witnesses for the `Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R` carrier
and the `ℚ` / `ℂ` specializations. -/
theorem matrix_sum_noncomm_witness {N : ℕ} (hN : 0 < N) {R : Type*} [Ring R] [Nontrivial R] :
    ∃ A B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R, A * B ≠ B * A := by
  let i0 : Fin N := ⟨0, hN⟩
  refine ⟨Matrix.fromBlocks 0 1 0 0, Matrix.fromBlocks 0 0 1 0, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R => M (.inl i0) (.inl i0)) h
  simp [Matrix.fromBlocks_multiply] at h00

theorem matrix_sum_1_C_noncomm :
    ∃ A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ, A * B ≠ B * A :=
  matrix_sum_noncomm_witness (N := 1) Nat.one_pos (R := ℂ)

theorem matrix_sum_1_Q_noncomm :
    ∃ A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ, A * B ≠ B * A :=
  matrix_sum_noncomm_witness (N := 1) Nat.one_pos (R := ℚ)

end TripletTheorems

/-- T17 non-vacuous constructive witness and `Inhabited` instance outside `section` `variable` blocks. -/
def canonicalOrthosymplecticTriplet1ℂ : OrthosymplecticTriplet 1 ℂ :=
  canonicalOrthosymplecticTriplet 1 ℂ

instance : Inhabited (OrthosymplecticTriplet 1 ℂ) :=
  ⟨canonicalOrthosymplecticTriplet1ℂ⟩

instance (R : Type*) [CommRing R] : Inhabited (OrthosymplecticTriplet 1 R) :=
  ⟨canonicalOrthosymplecticTriplet 1 R⟩

/-! ## Section 2: Super Heisenberg Algebra `SHA_{2M|2N}` & Infinite-Dim Fock Witness (Paper Sec 3) -/

/-- Super Heisenberg Algebra `SHA_{2M|2N}` over an associative `ℂ`-algebra `A`, with `M` bosonic
CCR modes `(b, b†)` and `N` fermionic CAR modes `(c, c†)`. -/
structure SuperHeisenbergSurface (M N : ℕ) (A : Type*) [Ring A] [Algebra ℂ A] where
  b : Fin M → A
  bdag : Fin M → A
  c : Fin N → A
  cdag : Fin N → A
  bb_comm : ∀ α β, b α * b β - b β * b α = 0
  bdag_bdag_comm : ∀ α β, bdag α * bdag β - bdag β * bdag α = 0
  b_bdag_comm : ∀ α β, b α * bdag β - bdag β * b α = if α = β then 1 else 0
  cc_anticomm : ∀ i j, c i * c j + c j * c i = 0
  cdag_cdag_anticomm : ∀ i j, cdag i * cdag j + cdag j * cdag i = 0
  c_cdag_anticomm : ∀ i j, c i * cdag j + cdag j * c i = if i = j then 1 else 0
  b_c_comm : ∀ α i, b α * c i = c i * b α
  b_cdag_comm : ∀ α i, b α * cdag i = cdag i * b α
  bdag_c_comm : ∀ α i, bdag α * c i = c i * bdag α
  bdag_cdag_comm : ∀ α i, bdag α * cdag i = cdag i * bdag α

section SuperHeisenbergBasics

variable {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- Symplectic oscillator coordinates `ξ̂_A` (covariant basis `b_α, b†_α`) (Eq. 3.11):
`ξ̂_α = (1/√2)(b_α + b_α†)` and `ξ̂_{α+M} = (-i/√2)(b_α† - b_α) = (i/√2)(b_α - b_α†)`,
matching `[ξ̂_a, ξ̂_b] = i ω_{ab}` with `ω = -ospSympForm`. -/
noncomputable def SuperHeisenbergSurface.xiCov (S : SuperHeisenbergSurface M N A) :
    Fin M ⊕ Fin M → A
  | .inl α => (1 / Real.sqrt 2 : ℂ) • (S.b α + S.bdag α)
  | .inr α => (-Complex.I / Real.sqrt 2 : ℂ) • (S.bdag α - S.b α)

/-- Fermionic Majorana/Clifford coordinates `λ̂_i` (`{λ̂_i, λ̂_j} = δ_{ij}`) from `c_i, c†_i`. -/
noncomputable def SuperHeisenbergSurface.lamCov (S : SuperHeisenbergSurface M N A) :
    Fin N ⊕ Fin N → A
  | .inl i => (1 / Real.sqrt 2 : ℂ) • (S.c i + S.cdag i)
  | .inr i => (Complex.I / Real.sqrt 2 : ℂ) • (S.cdag i - S.c i)

/-- Dual symplectic-raised bosonic vector `ξ̂^A_Ω = ∑_B Ω^{AB} ξ̂_B` (Eq. 3.12). -/
noncomputable def xiContraOmega (Ω : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)
    (xi : Fin M ⊕ Fin M → A) (a : Fin M ⊕ Fin M) : A :=
  ∑ b, Ω a b • xi b

/-- Metric-raised (dotted) bosonic vector `ξ̂^{Ȧ}_G = ∑_B G^{AB} ξ̂_B` (Eq. 3.15). -/
noncomputable def xiContraG (G : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)
    (xi : Fin M ⊕ Fin M → A) (a : Fin M ⊕ Fin M) : A :=
  ∑ b, G a b • xi b

/-- Metric-raised (dotted) fermionic vector `λ̂^{Ȧ}_G = ∑_B G^{AB} λ̂_B` (Eq. 3.12). -/
noncomputable def lamContraG (G : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (lam : Fin N ⊕ Fin N → A) (a : Fin N ⊕ Fin N) : A :=
  ∑ b, G a b • lam b

/-- Symplectic-raised (undotted) fermionic vector `λ̂^A_Ω = ∑_B Ω^{AB} λ̂_B` (Eq. 3.16). -/
noncomputable def lamContraOmega (Ω : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (lam : Fin N ⊕ Fin N → A) (a : Fin N ⊕ Fin N) : A :=
  ∑ b, Ω a b • lam b

/-- General triplet basis-change theorem (Eq. 3.11–3.16): raising `ξ` by `Ω` gives canonical
`[ξ̂^A_Ω, ξ̂_B] = i δ^A_B`, raising `ξ` by `G` gives `[ξ̂^{Ȧ}_G, ξ̂_B] = -i J^A_B`,
raising `λ` by `G` gives `{λ̂^{Ȧ}_G, λ̂_B} = δ^A_B`, and raising `λ` by `Ω` gives
`{λ̂_A, λ̂^B_Ω} = J^B_A`. -/
theorem triplet_basis_conversion_bosonic
    (T : OrthosymplecticTriplet M ℂ) (xi : Fin M ⊕ Fin M → A)
    (hxi : ∀ c b, xi c * xi b - xi b * xi c = (Complex.I * T.ω c b) • (1 : A))
    (a b : Fin M ⊕ Fin M) :
    (xiContraOmega T.Ω xi a * xi b - xi b * xiContraOmega T.Ω xi a =
      (if a = b then Complex.I else 0) • (1 : A)) ∧
    (xiContraG T.G xi a * xi b - xi b * xiContraG T.G xi a =
      (-Complex.I * T.J a b) • (1 : A)) := by
  constructor
  · unfold xiContraOmega
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ c, (T.Ω a c • xi c) * xi b - xi b * (T.Ω a c • xi c) =
        (T.Ω a c * (Complex.I * T.ω c b)) • (1 : A) := by
      intro c
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hxi c b, smul_smul]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    have hmul : (∑ c, T.Ω a c * (Complex.I * T.ω c b)) = Complex.I * (T.Ω * T.ω) a b := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hmul, T.Ω_mul_ω, Matrix.one_apply]
    split_ifs <;> simp
  · unfold xiContraG
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ c, (T.G a c • xi c) * xi b - xi b * (T.G a c • xi c) =
        (T.G a c * (Complex.I * T.ω c b)) • (1 : A) := by
      intro c
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hxi c b, smul_smul]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    have hmul : (∑ c, T.G a c * (Complex.I * T.ω c b)) = Complex.I * (T.G * T.ω) a b := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    have hJ : T.G * T.ω = -T.J := by
      rw [T.J_eq_neg_G_mul_ω, neg_neg]
    rw [hmul, hJ, Matrix.neg_apply]
    ring

theorem triplet_basis_conversion_fermionic
    (T : OrthosymplecticTriplet N ℂ) (lam : Fin N ⊕ Fin N → A)
    (hlam : ∀ c b, lam c * lam b + lam b * lam c = T.g c b • (1 : A))
    (a b : Fin N ⊕ Fin N) :
    (lamContraG T.G lam a * lam b + lam b * lamContraG T.G lam a =
      (if a = b then (1 : ℂ) else 0) • (1 : A)) ∧
    (lam a * lamContraOmega T.Ω lam b + lamContraOmega T.Ω lam b * lam a =
      T.J b a • (1 : A)) := by
  constructor
  · unfold lamContraG
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ c, (T.G a c • lam c) * lam b + lam b * (T.G a c • lam c) =
        (T.G a c * T.g c b) • (1 : A) := by
      intro c
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hlam c b, smul_smul]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    have hmul : (∑ c, T.G a c * T.g c b) = (T.G * T.g) a b := by
      rw [Matrix.mul_apply]
    rw [hmul, T.G_mul_g, Matrix.one_apply]
  · unfold lamContraOmega
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    have hterm : ∀ c, lam a * (T.Ω b c • lam c) + (T.Ω b c • lam c) * lam a =
        (T.Ω b c * T.g c a) • (1 : A) := by
      intro c
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hlam a c, smul_smul]
      have hsym : T.g a c = T.g c a := by
        have h := congrArg (fun M : Matrix _ _ ℂ => M a c) T.g_symm.symm
        simpa using h
      rw [hsym]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    have hmul : (∑ c, T.Ω b c * T.g c a) = (T.Ω * T.g) b a := by
      rw [Matrix.mul_apply]
    rw [hmul, ← T.J_def]

/-- For the canonical triplet (`Ω = J`, `G = 1`), `[b_α, b_β†] = δ_{αβ}` gives exact
bosonic symplectic commutation `[ξ̂_a, ξ̂_b] = i ω_{ab}` (Eq. 3.11). -/
theorem SuperHeisenbergSurface.xiCov_comm_canonical (S : SuperHeisenbergSurface M N A)
    (a b : Fin M ⊕ Fin M) :
    S.xiCov a * S.xiCov b - S.xiCov b * S.xiCov a =
      (Complex.I * (canonicalOrthosymplecticTriplet M ℂ).ω a b) • (1 : A) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hbb : ∀ α β, S.b α * S.b β = S.b β * S.b α :=
    fun α β => sub_eq_zero.mp (S.bb_comm α β)
  have hdd : ∀ α β, S.bdag α * S.bdag β = S.bdag β * S.bdag α :=
    fun α β => sub_eq_zero.mp (S.bdag_bdag_comm α β)
  have hbd : ∀ α β, S.b α * S.bdag β - S.bdag β * S.b α = if α = β then 1 else 0 :=
    S.b_bdag_comm
  rcases a with α | α <;> rcases b with β | β
  · simp only [SuperHeisenbergSurface.xiCov, canonicalOrthosymplecticTriplet, ospSympForm,
      Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, neg_zero, mul_zero, zero_smul]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
    have hzero : (S.b α + S.bdag α) * (S.b β + S.bdag β) -
        (S.b β + S.bdag β) * (S.b α + S.bdag α) = 0 := by
      have h1 : S.b α * S.bdag β = (if α = β then 1 else 0) + S.bdag β * S.b α :=
        sub_eq_iff_eq_add.mp (hbd α β)
      have h2 : S.b β * S.bdag α = (if β = α then 1 else 0) + S.bdag α * S.b β :=
        sub_eq_iff_eq_add.mp (hbd β α)
      by_cases hab : α = β
      · subst hab; simp [mul_add, add_mul, h1]
      · simp [hab, Ne.symm hab, mul_add, add_mul, h1, h2, hbb α β, hdd α β]; abel
    rw [hzero, smul_zero]
  · simp only [SuperHeisenbergSurface.xiCov, canonicalOrthosymplecticTriplet, ospSympForm,
      Matrix.neg_apply, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-Complex.I / (Real.sqrt 2 : ℂ)) _,
      ← smul_sub]
    have hcomm : (S.b α + S.bdag α) * (S.bdag β - S.b β) -
        (S.bdag β - S.b β) * (S.b α + S.bdag α) = if α = β then (2 : ℂ) • (1 : A) else 0 := by
      by_cases hab : α = β
      · subst hab
        simp only [↓reduceIte]
        calc (S.b α + S.bdag α) * (S.bdag α - S.b α) -
              (S.bdag α - S.b α) * (S.b α + S.bdag α)
            = (S.b α * S.bdag α - S.bdag α * S.b α) +
              (S.b α * S.bdag α - S.bdag α * S.b α) := by noncomm_ring
          _ = 1 + 1 := by simp only [hbd α α, ↓reduceIte]
          _ = (2 : ℂ) • (1 : A) := by rw [two_smul]
      · simp only [hab, ↓reduceIte]
        calc (S.b α + S.bdag α) * (S.bdag β - S.b β) -
              (S.bdag β - S.b β) * (S.b α + S.bdag α)
            = (S.b α * S.bdag β - S.bdag β * S.b α) +
              (S.b β * S.bdag α - S.bdag α * S.b β) +
              (S.bdag α * S.bdag β - S.bdag β * S.bdag α) -
              (S.b α * S.b β - S.b β * S.b α) := by noncomm_ring
          _ = 0 := by
            rw [hbd α β, hbd β α, S.bdag_bdag_comm α β, S.bb_comm α β]
            simp [hab, Ne.symm hab]
    rw [hcomm]
    by_cases hab : α = β
    · simp only [hab, ↓reduceIte, mul_one, mul_neg]
      rw [smul_smul]
      congr 1
      have hr : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
      field_simp [hr]
      rw [hsqrt]
    · simp [hab]
  · simp only [SuperHeisenbergSurface.xiCov, canonicalOrthosymplecticTriplet, ospSympForm,
      Matrix.neg_apply, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, neg_neg]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (1 / (Real.sqrt 2 : ℂ)) _, ← smul_sub]
    have hcomm : (S.bdag α - S.b α) * (S.b β + S.bdag β) -
        (S.b β + S.bdag β) * (S.bdag α - S.b α) = if α = β then (-2 : ℂ) • (1 : A) else 0 := by
      by_cases hab : α = β
      · subst hab
        simp only [↓reduceIte]
        calc (S.bdag α - S.b α) * (S.b α + S.bdag α) -
              (S.b α + S.bdag α) * (S.bdag α - S.b α)
            = -(S.b α * S.bdag α - S.bdag α * S.b α) -
              (S.b α * S.bdag α - S.bdag α * S.b α) := by noncomm_ring
          _ = -(1 : A) - 1 := by simp only [hbd α α, ↓reduceIte]
          _ = (-2 : ℂ) • (1 : A) := by
              rw [neg_smul, two_smul, neg_add, sub_eq_add_neg]
      · simp only [hab, ↓reduceIte]
        calc (S.bdag α - S.b α) * (S.b β + S.bdag β) -
              (S.b β + S.bdag β) * (S.bdag α - S.b α)
            = -(S.b α * S.bdag β - S.bdag β * S.b α) -
              (S.b β * S.bdag α - S.bdag α * S.b β) +
              (S.bdag α * S.bdag β - S.bdag β * S.bdag α) -
              (S.b α * S.b β - S.b β * S.b α) := by noncomm_ring
          _ = 0 := by
            rw [hbd α β, hbd β α, S.bdag_bdag_comm α β, S.bb_comm α β]
            simp [hab, Ne.symm hab]
    rw [hcomm]
    by_cases hab : α = β
    · simp only [hab, ↓reduceIte, mul_one]
      rw [smul_smul]
      congr 1
      have hr : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
      field_simp [hr]
      rw [hsqrt]
    · simp [hab]
  · simp only [SuperHeisenbergSurface.xiCov, canonicalOrthosymplecticTriplet, ospSympForm,
      Matrix.neg_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, neg_zero, mul_zero, zero_smul]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
    have hzero : (S.bdag α - S.b α) * (S.bdag β - S.b β) -
        (S.bdag β - S.b β) * (S.bdag α - S.b α) = 0 := by
      by_cases hab : α = β
      · subst hab; simp
      · calc (S.bdag α - S.b α) * (S.bdag β - S.b β) -
              (S.bdag β - S.b β) * (S.bdag α - S.b α)
            = (S.bdag α * S.bdag β - S.bdag β * S.bdag α) +
              (S.b α * S.b β - S.b β * S.b α) -
              (S.b α * S.bdag β - S.bdag β * S.b α) +
              (S.b β * S.bdag α - S.bdag α * S.b β) := by noncomm_ring
          _ = 0 := by
            rw [S.bdag_bdag_comm α β, S.bb_comm α β, hbd α β, hbd β α]
            simp [hab, Ne.symm hab]
    rw [hzero, smul_zero]

/-- Fermionic Clifford anticommutation `{λ̂_a, λ̂_b} = g_{ab} · 1` for the canonical triplet
(`g = 1`) (Eq. 3.11). -/
theorem SuperHeisenbergSurface.lamCov_anticomm_canonical (S : SuperHeisenbergSurface M N A)
    (a b : Fin N ⊕ Fin N) :
    S.lamCov a * S.lamCov b + S.lamCov b * S.lamCov a =
      ((canonicalOrthosymplecticTriplet N ℂ).g a b) • (1 : A) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hcc := S.cc_anticomm
  have hdd := S.cdag_cdag_anticomm
  have hcd := S.c_cdag_anticomm
  rcases a with i | i <;> rcases b with j | j
  · simp only [SuperHeisenbergSurface.lamCov, canonicalOrthosymplecticTriplet,
      Matrix.one_apply, Sum.inl.injEq]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add]
    have hsum : (S.c i + S.cdag i) * (S.c j + S.cdag j) +
        (S.c j + S.cdag j) * (S.c i + S.cdag i) =
        if i = j then (2 : ℂ) • (1 : A) else 0 := by
      calc (S.c i + S.cdag i) * (S.c j + S.cdag j) +
            (S.c j + S.cdag j) * (S.c i + S.cdag i)
          = (S.c i * S.c j + S.c j * S.c i) +
            (S.cdag i * S.cdag j + S.cdag j * S.cdag i) +
            (S.c i * S.cdag j + S.cdag j * S.c i) +
            (S.c j * S.cdag i + S.cdag i * S.c j) := by noncomm_ring
        _ = (if i = j then (1 : A) else 0) + (if j = i then 1 else 0) := by
            rw [hcc i j, hdd i j, hcd i j, hcd j i, zero_add, zero_add]
        _ = if i = j then (2 : ℂ) • (1 : A) else 0 := by
            by_cases hij : i = j
            · subst hij; simp [two_smul]
            · simp [hij, Ne.symm hij]
    rw [hsum]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, one_smul]
      rw [smul_smul]
      have hc : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * (2 : ℂ) = 1 := by
        have hr : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
        field_simp [hr]
        rw [hsqrt]
      rw [hc, one_smul]
    · simp [hij]
  · simp only [SuperHeisenbergSurface.lamCov, canonicalOrthosymplecticTriplet,
      Matrix.one_apply, reduceCtorEq, ↓reduceIte, zero_smul]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (Complex.I / (Real.sqrt 2 : ℂ)) _, ← smul_add]
    have hzero : (S.c i + S.cdag i) * (S.cdag j - S.c j) +
        (S.cdag j - S.c j) * (S.c i + S.cdag i) = 0 := by
      calc (S.c i + S.cdag i) * (S.cdag j - S.c j) +
            (S.cdag j - S.c j) * (S.c i + S.cdag i)
          = -(S.c i * S.c j + S.c j * S.c i) +
            (S.cdag i * S.cdag j + S.cdag j * S.cdag i) +
            (S.c i * S.cdag j + S.cdag j * S.c i) -
            (S.c j * S.cdag i + S.cdag i * S.c j) := by noncomm_ring
        _ = 0 := by
            rw [hcc i j, hdd i j, hcd i j, hcd j i]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij]
    rw [hzero, smul_zero]
  · simp only [SuperHeisenbergSurface.lamCov, canonicalOrthosymplecticTriplet,
      Matrix.one_apply, reduceCtorEq, ↓reduceIte, zero_smul]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (1 / (Real.sqrt 2 : ℂ)) _, ← smul_add]
    have hzero : (S.cdag i - S.c i) * (S.c j + S.cdag j) +
        (S.c j + S.cdag j) * (S.cdag i - S.c i) = 0 := by
      calc (S.cdag i - S.c i) * (S.c j + S.cdag j) +
            (S.c j + S.cdag j) * (S.cdag i - S.c i)
          = -(S.c i * S.c j + S.c j * S.c i) +
            (S.cdag i * S.cdag j + S.cdag j * S.cdag i) -
            (S.c i * S.cdag j + S.cdag j * S.c i) +
            (S.c j * S.cdag i + S.cdag i * S.c j) := by noncomm_ring
        _ = 0 := by
            rw [hcc i j, hdd i j, hcd i j, hcd j i]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij]
    rw [hzero, smul_zero]
  · simp only [SuperHeisenbergSurface.lamCov, canonicalOrthosymplecticTriplet,
      Matrix.one_apply, Sum.inr.injEq]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add]
    have hsum : (S.cdag i - S.c i) * (S.cdag j - S.c j) +
        (S.cdag j - S.c j) * (S.cdag i - S.c i) =
        if i = j then (-2 : ℂ) • (1 : A) else 0 := by
      have hexp : (S.cdag i - S.c i) * (S.cdag j - S.c j) +
            (S.cdag j - S.c j) * (S.cdag i - S.c i) =
          (S.c i * S.c j + S.c j * S.c i) +
            (S.cdag i * S.cdag j + S.cdag j * S.cdag i) -
            (S.c i * S.cdag j + S.cdag j * S.c i) -
            (S.c j * S.cdag i + S.cdag i * S.c j) := by noncomm_ring
      rw [hexp, hcc i j, hdd i j, hcd i j, hcd j i, zero_add, zero_sub]
      by_cases hij : i = j
      · subst hij; simp [neg_smul, two_smul, sub_eq_add_neg]
      · simp [hij, Ne.symm hij]
    rw [hsum]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, one_smul]
      rw [smul_smul]
      have hc : (Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ)) * (-2 : ℂ) = 1 := by
        have hr : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
        field_simp [hr]
        rw [hsqrt, Complex.I_sq]
        ring
      rw [hc, one_smul]
    · simp [hij]

/-- Specialization of mixed-basis conversion to the canonical triplet (Eq. 3.15–3.16). -/
theorem SuperHeisenbergSurface.mixed_basis_canonical (S : SuperHeisenbergSurface M N A)
    (a b : Fin M ⊕ Fin M) (c d : Fin N ⊕ Fin N) :
    (xiContraG (canonicalOrthosymplecticTriplet M ℂ).G S.xiCov a * S.xiCov b -
      S.xiCov b * xiContraG (canonicalOrthosymplecticTriplet M ℂ).G S.xiCov a =
      (-Complex.I * (canonicalOrthosymplecticTriplet M ℂ).J a b) • (1 : A)) ∧
    (S.lamCov c * lamContraOmega (canonicalOrthosymplecticTriplet N ℂ).Ω S.lamCov d +
      lamContraOmega (canonicalOrthosymplecticTriplet N ℂ).Ω S.lamCov d * S.lamCov c =
      (canonicalOrthosymplecticTriplet N ℂ).J d c • (1 : A)) :=
  ⟨(triplet_basis_conversion_bosonic (canonicalOrthosymplecticTriplet M ℂ)
      S.xiCov S.xiCov_comm_canonical a b).2,
   (triplet_basis_conversion_fermionic (canonicalOrthosymplecticTriplet N ℂ)
      S.lamCov S.lamCov_anticomm_canonical c d).2⟩

/-- Quadratic `osp(2N|2M)` oscillator realization (Eq. 3.20–3.26):
`K_{AB} = (1/2) (ξ̂_A ξ̂_B + ξ̂_B ξ̂_A)` (`sp(2M)`),
`J_{AB} = (1/2) (λ̂_A λ̂_B - λ̂_B λ̂_A)` (`so(2N)`),
`F_{AB} = ξ̂_A λ̂_B` (odd generators). -/
noncomputable def SuperHeisenbergSurface.genK (S : SuperHeisenbergSurface M N A)
    (a b : Fin M ⊕ Fin M) : A :=
  ((1 / 2 : ℂ)) • (S.xiCov a * S.xiCov b + S.xiCov b * S.xiCov a)

noncomputable def SuperHeisenbergSurface.genJ (S : SuperHeisenbergSurface M N A)
    (a b : Fin N ⊕ Fin N) : A :=
  ((1 / 2 : ℂ)) • (S.lamCov a * S.lamCov b - S.lamCov b * S.lamCov a)

noncomputable def SuperHeisenbergSurface.genF (S : SuperHeisenbergSurface M N A)
    (a : Fin M ⊕ Fin M) (b : Fin N ⊕ Fin N) : A :=
  S.xiCov a * S.lamCov b

theorem SuperHeisenbergSurface.xiCov_lamCov_comm (S : SuperHeisenbergSurface M N A)
    (a : Fin M ⊕ Fin M) (b : Fin N ⊕ Fin N) :
    S.xiCov a * S.lamCov b = S.lamCov b * S.xiCov a := by
  have hbc := S.b_c_comm
  have hbcd := S.b_cdag_comm
  have hdc := S.bdag_c_comm
  have hdcd := S.bdag_cdag_comm
  rcases a with α | α <;> rcases b with i | i <;>
  · simp only [SuperHeisenbergSurface.xiCov, SuperHeisenbergSurface.lamCov]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]
    congr 1
    simp only [mul_add, add_mul, mul_sub, sub_mul, hbc, hbcd, hdc, hdcd]
    abel

/-- Odd-generator action `{F_{ab}, λ̂_c} = g_{bc} ξ̂_a` and `[F_{ab}, ξ̂_c] = i ω_{ac} λ̂_b`
for the canonical triplet (Eq. 3.23). -/
theorem SuperHeisenbergSurface.genF_graded_actions (S : SuperHeisenbergSurface M N A)
    (a c : Fin M ⊕ Fin M) (b d : Fin N ⊕ Fin N) :
    (S.genF a b * S.lamCov d + S.lamCov d * S.genF a b =
      (canonicalOrthosymplecticTriplet N ℂ).g b d • S.xiCov a) ∧
    (S.genF a b * S.xiCov c - S.xiCov c * S.genF a b =
      (Complex.I * (canonicalOrthosymplecticTriplet M ℂ).ω a c) • S.lamCov b) := by
  constructor
  · unfold SuperHeisenbergSurface.genF
    calc S.xiCov a * S.lamCov b * S.lamCov d + S.lamCov d * (S.xiCov a * S.lamCov b)
        = S.xiCov a * (S.lamCov b * S.lamCov d) + (S.lamCov d * S.xiCov a) * S.lamCov b := by
          simp only [mul_assoc]
      _ = S.xiCov a * (S.lamCov b * S.lamCov d) + (S.xiCov a * S.lamCov d) * S.lamCov b := by
          rw [S.xiCov_lamCov_comm a d]
      _ = S.xiCov a * (S.lamCov b * S.lamCov d + S.lamCov d * S.lamCov b) := by noncomm_ring
      _ = S.xiCov a * ((canonicalOrthosymplecticTriplet N ℂ).g b d • (1 : A)) := by
          rw [S.lamCov_anticomm_canonical b d]
      _ = (canonicalOrthosymplecticTriplet N ℂ).g b d • S.xiCov a := by
          rw [mul_smul_comm, mul_one]
  · unfold SuperHeisenbergSurface.genF
    calc S.xiCov a * S.lamCov b * S.xiCov c - S.xiCov c * (S.xiCov a * S.lamCov b)
        = S.xiCov a * (S.lamCov b * S.xiCov c) - S.xiCov c * S.xiCov a * S.lamCov b := by
          simp only [mul_assoc]
      _ = S.xiCov a * (S.xiCov c * S.lamCov b) - S.xiCov c * S.xiCov a * S.lamCov b := by
          rw [← S.xiCov_lamCov_comm c b]
      _ = (S.xiCov a * S.xiCov c - S.xiCov c * S.xiCov a) * S.lamCov b := by noncomm_ring
      _ = ((Complex.I * (canonicalOrthosymplecticTriplet M ℂ).ω a c) • (1 : A)) * S.lamCov b := by
          rw [S.xiCov_comm_canonical a c]
      _ = (Complex.I * (canonicalOrthosymplecticTriplet M ℂ).ω a c) • S.lamCov b := by
          rw [smul_mul_assoc, one_mul]

/-- Anticommutator of two quadratic odd generators `{F_{ab}, F_{cd}}` closes into
`g_{bd} K_{ac} + i ω_{ac} J_{bd}` in `osp(2N|2M)` (Eq. 3.24). -/
theorem SuperHeisenbergSurface.genF_anticomm (S : SuperHeisenbergSurface M N A)
    (a c : Fin M ⊕ Fin M) (b d : Fin N ⊕ Fin N) :
    S.genF a b * S.genF c d + S.genF c d * S.genF a b =
      (canonicalOrthosymplecticTriplet N ℂ).g b d • S.genK a c +
      (Complex.I * (canonicalOrthosymplecticTriplet M ℂ).ω a c) • S.genJ b d := by
  have h1 : S.lamCov b * S.lamCov d + S.lamCov d * S.lamCov b =
      (canonicalOrthosymplecticTriplet N ℂ).g b d • (1 : A) :=
    S.lamCov_anticomm_canonical b d
  have h2 : S.xiCov a * S.xiCov c - S.xiCov c * S.xiCov a =
      (Complex.I * (canonicalOrthosymplecticTriplet M ℂ).ω a c) • (1 : A) :=
    S.xiCov_comm_canonical a c
  have hcomm_bc : S.lamCov b * S.xiCov c = S.xiCov c * S.lamCov b :=
    (S.xiCov_lamCov_comm c b).symm
  have hcomm_da : S.lamCov d * S.xiCov a = S.xiCov a * S.lamCov d :=
    (S.xiCov_lamCov_comm a d).symm
  have h2lhs : (2 : ℂ) • (S.genF a b * S.genF c d + S.genF c d * S.genF a b) =
      (2 : ℂ) • ((canonicalOrthosymplecticTriplet N ℂ).g b d • S.genK a c +
        (Complex.I * (canonicalOrthosymplecticTriplet M ℂ).ω a c) • S.genJ b d) := by
    unfold SuperHeisenbergSurface.genF SuperHeisenbergSurface.genK SuperHeisenbergSurface.genJ
    have hc1 : (2 : ℂ) • ((canonicalOrthosymplecticTriplet N ℂ).g b d •
          ((1 / 2 : ℂ) • (S.xiCov a * S.xiCov c + S.xiCov c * S.xiCov a))) =
        (canonicalOrthosymplecticTriplet N ℂ).g b d •
          (S.xiCov a * S.xiCov c + S.xiCov c * S.xiCov a) := by
      rw [smul_comm (2 : ℂ), smul_smul (2 : ℂ) (1 / 2 : ℂ)]
      norm_num
    have hc2 : (2 : ℂ) • ((Complex.I * (canonicalOrthosymplecticTriplet M ℂ).ω a c) •
          ((1 / 2 : ℂ) • (S.lamCov b * S.lamCov d - S.lamCov d * S.lamCov b))) =
        (Complex.I * (canonicalOrthosymplecticTriplet M ℂ).ω a c) •
          (S.lamCov b * S.lamCov d - S.lamCov d * S.lamCov b) := by
      rw [smul_comm (2 : ℂ), smul_smul (2 : ℂ) (1 / 2 : ℂ)]
      norm_num
    rw [smul_add (2 : ℂ), smul_add (2 : ℂ), hc1, hc2]
    have hF1 : S.xiCov a * S.lamCov b * (S.xiCov c * S.lamCov d) =
        S.xiCov a * S.xiCov c * (S.lamCov b * S.lamCov d) := by
      calc S.xiCov a * S.lamCov b * (S.xiCov c * S.lamCov d)
          = S.xiCov a * (S.lamCov b * S.xiCov c) * S.lamCov d := by simp only [mul_assoc]
        _ = S.xiCov a * (S.xiCov c * S.lamCov b) * S.lamCov d := by rw [hcomm_bc]
        _ = S.xiCov a * S.xiCov c * (S.lamCov b * S.lamCov d) := by simp only [mul_assoc]
    have hF2 : S.xiCov c * S.lamCov d * (S.xiCov a * S.lamCov b) =
        S.xiCov c * S.xiCov a * (S.lamCov d * S.lamCov b) := by
      calc S.xiCov c * S.lamCov d * (S.xiCov a * S.lamCov b)
          = S.xiCov c * (S.lamCov d * S.xiCov a) * S.lamCov b := by simp only [mul_assoc]
        _ = S.xiCov c * (S.xiCov a * S.lamCov d) * S.lamCov b := by rw [hcomm_da]
        _ = S.xiCov c * S.xiCov a * (S.lamCov d * S.lamCov b) := by simp only [mul_assoc]
    rw [hF1, hF2, two_smul ℂ, two_smul ℂ]
    have hK_eq : (canonicalOrthosymplecticTriplet N ℂ).g b d •
          (S.xiCov a * S.xiCov c + S.xiCov c * S.xiCov a) =
        (S.lamCov b * S.lamCov d + S.lamCov d * S.lamCov b) *
          (S.xiCov a * S.xiCov c + S.xiCov c * S.xiCov a) := by
      rw [h1, smul_mul_assoc, one_mul]
    have hJ_eq : (Complex.I * (canonicalOrthosymplecticTriplet M ℂ).ω a c) •
          (S.lamCov b * S.lamCov d - S.lamCov d * S.lamCov b) =
        (S.xiCov a * S.xiCov c - S.xiCov c * S.xiCov a) *
          (S.lamCov b * S.lamCov d - S.lamCov d * S.lamCov b) := by
      rw [h2, smul_mul_assoc, one_mul]
    have hcomm_bd_ac : (S.lamCov b * S.lamCov d + S.lamCov d * S.lamCov b) *
          (S.xiCov a * S.xiCov c + S.xiCov c * S.xiCov a) =
        (S.xiCov a * S.xiCov c + S.xiCov c * S.xiCov a) *
          (S.lamCov b * S.lamCov d + S.lamCov d * S.lamCov b) := by
      rw [h1, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [hK_eq, hJ_eq, hcomm_bd_ac]
    noncomm_ring
  exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) h2lhs

end SuperHeisenbergBasics

/-! ### Infinite-Dimensional Algebraic Fock Witness for `SuperHeisenbergSurface` (T17) -/

section FockWitness

/-- Infinite-dimensional algebraic super-Fock space:
`ℂ[z₀, ..., z_{M-1}] ⊗_ℂ Λ(ℂ^N)` implemented natively via `MvPolynomial (Fin M) ℂ ⊗[ℂ] CliffordAlgebra 0`. -/
abbrev FockSpace (M N : ℕ) : Type :=
  MvPolynomial (Fin M) ℂ ⊗[ℂ] CliffordAlgebra (0 : QuadraticForm ℂ (Fin N → ℂ))

private theorem pderiv_comm_apply {M : ℕ} (α β : Fin M) (p : MvPolynomial (Fin M) ℂ) :
    MvPolynomial.pderiv α (MvPolynomial.pderiv β p) =
      MvPolynomial.pderiv β (MvPolynomial.pderiv α p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p γ hp =>
    have h1 : MvPolynomial.pderiv α (p * MvPolynomial.X γ) =
        MvPolynomial.X γ * MvPolynomial.pderiv α p +
        (if γ = α then p else 0) := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
      by_cases h : γ = α
      · simp [h, add_comm]
      · simp [h]
    have h2 : MvPolynomial.pderiv β (p * MvPolynomial.X γ) =
        MvPolynomial.X γ * MvPolynomial.pderiv β p +
        (if γ = β then p else 0) := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
      by_cases h : γ = β
      · simp [h, add_comm]
      · simp [h]
    have hX1 : MvPolynomial.pderiv β (MvPolynomial.X γ * MvPolynomial.pderiv α p) =
        MvPolynomial.X γ * MvPolynomial.pderiv β (MvPolynomial.pderiv α p) +
        (if γ = β then MvPolynomial.pderiv α p else 0) := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
      by_cases h : γ = β
      · simp [h, add_comm]
      · simp [h]
    have hX2 : MvPolynomial.pderiv α (MvPolynomial.X γ * MvPolynomial.pderiv β p) =
        MvPolynomial.X γ * MvPolynomial.pderiv α (MvPolynomial.pderiv β p) +
        (if γ = α then MvPolynomial.pderiv β p else 0) := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
      by_cases h : γ = α
      · simp [h, add_comm]
      · simp [h]
    rw [h1, h2, map_add, map_add, hX1, hX2, hp]
    by_cases hα : γ = α <;> by_cases hβ : γ = β
    · rw [← hα, ← hβ]
    · rw [← hα]; simp [hβ]
    · rw [← hβ]; simp [hα]
    · simp [hα, hβ]

private theorem pderiv_mulX_comm_apply {M : ℕ} (α β : Fin M) (p : MvPolynomial (Fin M) ℂ) :
    MvPolynomial.pderiv α (MvPolynomial.X β * p) - MvPolynomial.X β * MvPolynomial.pderiv α p =
      if α = β then p else 0 := by
  rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul]
  by_cases h : α = β
  · subst h; simp
  · simp [h]

private noncomputable def fockB {M N : ℕ} (α : Fin M) : Module.End ℂ (FockSpace M N) :=
  (MvPolynomial.pderiv (R := ℂ) α).toLinearMap.rTensor _

private noncomputable def fockBdag {M N : ℕ} (α : Fin M) : Module.End ℂ (FockSpace M N) :=
  (LinearMap.mulLeft ℂ (MvPolynomial.X α : MvPolynomial (Fin M) ℂ)).rTensor _

private noncomputable def fockC {M N : ℕ} (i : Fin N) : Module.End ℂ (FockSpace M N) :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin N → ℂ)))
    (LinearMap.proj i)).lTensor _

private noncomputable def fockCdag {M N : ℕ} (i : Fin N) : Module.End ℂ (FockSpace M N) :=
  (LinearMap.mulLeft ℂ (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ))
    (Pi.single i (1 : ℂ)))).lTensor _

/-- Constructive infinite-dimensional Fock representation of `SuperHeisenbergSurface M N`. -/
noncomputable def fockSuperHeisenbergSurface (M N : ℕ) :
    SuperHeisenbergSurface M N (Module.End ℂ (FockSpace M N)) where
  b := fockB
  bdag := fockBdag
  c := fockC
  cdag := fockCdag
  bb_comm α β := by
    apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul p q =>
      simp only [fockB, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.rTensor_tmul,
        LinearMap.zero_apply]
      change (MvPolynomial.pderiv α (MvPolynomial.pderiv β p)) ⊗ₜ[ℂ] q -
          (MvPolynomial.pderiv β (MvPolynomial.pderiv α p)) ⊗ₜ[ℂ] q = 0
      rw [pderiv_comm_apply, sub_self]
    | add x y hx hy =>
      simp only [LinearMap.sub_apply, map_add, LinearMap.zero_apply] at hx hy ⊢
      rw [hx, hy, add_zero]
  bdag_bdag_comm α β := by
    apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul p q =>
      simp only [fockBdag, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.rTensor_tmul,
        LinearMap.mulLeft_apply, LinearMap.zero_apply]
      rw [← mul_assoc, mul_comm (MvPolynomial.X α) (MvPolynomial.X β), mul_assoc, sub_self]
    | add x y hx hy =>
      simp only [LinearMap.sub_apply, map_add, LinearMap.zero_apply] at hx hy ⊢
      rw [hx, hy, add_zero]
  b_bdag_comm α β := by
    apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul p q =>
      simp only [fockB, fockBdag, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.rTensor_tmul,
        LinearMap.mulLeft_apply]
      change MvPolynomial.pderiv α (MvPolynomial.X β * p) ⊗ₜ[ℂ] q -
          (MvPolynomial.X β * MvPolynomial.pderiv α p) ⊗ₜ[ℂ] q =
        (if α = β then (1 : Module.End ℂ (FockSpace M N)) else 0) (p ⊗ₜ[ℂ] q)
      rw [← TensorProduct.sub_tmul, pderiv_mulX_comm_apply]
      split_ifs <;> simp
    | add x y hx hy =>
      simp only [LinearMap.sub_apply, map_add] at hx hy ⊢
      split_ifs with h
      · simp only [h, ↓reduceIte, one_apply_eq_self] at hx hy ⊢
        rw [hx, hy]
      · simp only [h, ↓reduceIte, LinearMap.zero_apply] at hx hy ⊢
        rw [hx, hy, add_zero]
  cc_anticomm i j := by
    apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul p q =>
      simp only [fockC, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.lTensor_tmul,
        LinearMap.zero_apply]
      rw [← TensorProduct.tmul_add, CliffordAlgebra.contractLeft_comm, neg_add_cancel,
        TensorProduct.tmul_zero]
    | add x y hx hy =>
      simp only [LinearMap.add_apply, map_add, LinearMap.zero_apply] at hx hy ⊢
      rw [hx, hy]
  cdag_cdag_anticomm i j := by
    apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul p q =>
      simp only [fockCdag, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.lTensor_tmul,
        LinearMap.mulLeft_apply, LinearMap.zero_apply]
      have h0 : CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) (Pi.single i (1 : ℂ)) *
          CliffordAlgebra.ι 0 (Pi.single j 1) +
          CliffordAlgebra.ι 0 (Pi.single j 1) * CliffordAlgebra.ι 0 (Pi.single i 1) = 0 := by
        simp
      rw [← TensorProduct.tmul_add, ← mul_assoc, ← mul_assoc, ← add_mul, h0, zero_mul,
        TensorProduct.tmul_zero]
    | add x y hx hy =>
      simp only [LinearMap.add_apply, map_add, LinearMap.zero_apply] at hx hy ⊢
      rw [hx, hy]
  c_cdag_anticomm i j := by
    apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul p q =>
      simp only [fockC, fockCdag, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.lTensor_tmul,
        LinearMap.mulLeft_apply]
      rw [← TensorProduct.tmul_add, CliffordAlgebra.contractLeft_ι_mul, LinearMap.proj_apply]
      have hproj : (Pi.single j (1 : ℂ) : Fin N → ℂ) i = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hproj, sub_add_cancel]
      split_ifs <;> simp
    | add x y hx hy =>
      simp only [LinearMap.add_apply, map_add] at hx hy ⊢
      split_ifs with h
      · simp only [h, ↓reduceIte, one_apply_eq_self] at hx hy ⊢
        rw [hx, hy]
      · simp only [h, ↓reduceIte, LinearMap.zero_apply] at hx hy ⊢
        rw [hx, hy]
  b_c_comm α i := by
    apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul p q => simp [fockB, fockC, mul_apply_eq_comp]
    | add x y hx hy => simp only [mul_apply_eq_comp, map_add] at hx hy ⊢; rw [hx, hy]
  b_cdag_comm α i := by
    apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul p q => simp [fockB, fockCdag, mul_apply_eq_comp]
    | add x y hx hy => simp only [mul_apply_eq_comp, map_add] at hx hy ⊢; rw [hx, hy]
  bdag_c_comm α i := by
    apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul p q => simp [fockBdag, fockC, mul_apply_eq_comp]
    | add x y hx hy => simp only [mul_apply_eq_comp, map_add] at hx hy ⊢; rw [hx, hy]
  bdag_cdag_comm α i := by
    apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul p q => simp [fockBdag, fockCdag, mul_apply_eq_comp]
    | add x y hx hy => simp only [mul_apply_eq_comp, map_add] at hx hy ⊢; rw [hx, hy]

private noncomputable def fockCounit (M N : ℕ) : FockSpace M N →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun p => (MvPolynomial.eval 0 p) •
        (CliffordAlgebra.lift (0 : QuadraticForm ℂ (Fin N → ℂ))
          ⟨0, fun _ => by simp⟩ : CliffordAlgebra 0 →ₐ[ℂ] ℂ).toLinearMap
      map_add' := fun p q => by ext x; simp [add_smul]
      map_smul' := fun c p => by ext x; simp [smul_smul] }

private theorem fockCounit_one_one (M N : ℕ) :
    fockCounit M N ((1 : MvPolynomial (Fin M) ℂ) ⊗ₜ[ℂ] (1 : CliffordAlgebra 0)) = 1 := by
  simp [fockCounit]

/-- Non-commutativity witness on `Module.End ℂ (FockSpace 1 1)`: `b₀ * b₀† ≠ b₀† * b₀`. -/
theorem fock_b_bdag_ne_comm :
    (fockSuperHeisenbergSurface 1 1).b 0 * (fockSuperHeisenbergSurface 1 1).bdag 0 ≠
    (fockSuperHeisenbergSurface 1 1).bdag 0 * (fockSuperHeisenbergSurface 1 1).b 0 := by
  intro h
  have h1 := (fockSuperHeisenbergSurface 1 1).b_bdag_comm 0 0
  rw [h, sub_self] at h1
  simp only [↓reduceIte] at h1
  have h2 := congrArg (fun f : Module.End ℂ (FockSpace 1 1) =>
    fockCounit 1 1 (f ((1 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ] (1 : CliffordAlgebra 0)))) h1
  simp only [LinearMap.zero_apply, map_zero, one_apply_eq_self, fockCounit_one_one] at h2
  exact zero_ne_one h2

end FockWitness

/-- T17 non-vacuous `Inhabited` instance for `SuperHeisenbergSurface` outside `section`
`variable` blocks (typeclass binders only). -/
noncomputable instance : Inhabited (SuperHeisenbergSurface 1 1 (Module.End ℂ (FockSpace 1 1))) :=
  ⟨fockSuperHeisenbergSurface 1 1⟩

/-! ## Section 3: `osp(2|2)` Oscillator Algebra, Casimirs, Countermodels & Super-Virasoro (Sec 4.1, App A) -/

/-- Abstract `osp(2|2)` Lie superalgebra presentation in an associative `ℂ`-algebra `A`
with all 8 generators (`J0, S0, Sp, Sm, Fpp, Fpm, Fmp, Fmm`) and exact graded brackets
(correcting Eq. 4.10's `-p/2` typo to `+(p/2)`). -/
structure OSp22LieData (A : Type*) [Ring A] [Algebra ℂ A] where
  J0 : A
  S0 : A
  Sp : A
  Sm : A
  Fpp : A
  Fpm : A
  Fmp : A
  Fmm : A
  S0_Sp : S0 * Sp - Sp * S0 = Sp
  S0_Sm : S0 * Sm - Sm * S0 = -Sm
  Sp_Sm : Sp * Sm - Sm * Sp = -(2 : ℂ) • S0
  J0_S0 : J0 * S0 - S0 * J0 = 0
  J0_Sp : J0 * Sp - Sp * J0 = 0
  J0_Sm : J0 * Sm - Sm * J0 = 0
  Fpp_sq : Fpp * Fpp = 0
  Fpm_sq : Fpm * Fpm = 0
  Fmp_sq : Fmp * Fmp = 0
  Fmm_sq : Fmm * Fmm = 0
  Fmm_Fpp : Fmm * Fpp + Fpp * Fmm = (2 : ℂ) • S0 - (2 : ℂ) • J0
  Fpm_Fmp : Fpm * Fmp + Fmp * Fpm = (2 : ℂ) • S0 + (2 : ℂ) • J0
  Fmm_Fpm : Fmm * Fpm + Fpm * Fmm = (2 : ℂ) • Sm
  Fmp_Fpp : Fmp * Fpp + Fpp * Fmp = (2 : ℂ) • Sp
  Fmm_Fmp : Fmm * Fmp + Fmp * Fmm = 0
  Fpp_Fpm : Fpp * Fpm + Fpm * Fpp = 0
  J0_Fpp : J0 * Fpp - Fpp * J0 = (1 / 2 : ℂ) • Fpp
  J0_Fpm : J0 * Fpm - Fpm * J0 = (1 / 2 : ℂ) • Fpm
  J0_Fmp : J0 * Fmp - Fmp * J0 = (-1 / 2 : ℂ) • Fmp
  J0_Fmm : J0 * Fmm - Fmm * J0 = (-1 / 2 : ℂ) • Fmm
  S0_Fpp : S0 * Fpp - Fpp * S0 = (1 / 2 : ℂ) • Fpp
  S0_Fpm : S0 * Fpm - Fpm * S0 = (-1 / 2 : ℂ) • Fpm
  S0_Fmp : S0 * Fmp - Fmp * S0 = (1 / 2 : ℂ) • Fmp
  S0_Fmm : S0 * Fmm - Fmm * S0 = (-1 / 2 : ℂ) • Fmm
  Sp_Fpm : Sp * Fpm - Fpm * Sp = -Fpp
  Sp_Fmm : Sp * Fmm - Fmm * Sp = -Fmp
  Sp_Fpp : Sp * Fpp - Fpp * Sp = 0
  Sp_Fmp : Sp * Fmp - Fmp * Sp = 0
  Sm_Fpp : Sm * Fpp - Fpp * Sm = Fpm
  Sm_Fmp : Sm * Fmp - Fmp * Sm = Fmm
  Sm_Fpm : Sm * Fpm - Fpm * Sm = 0
  Sm_Fmm : Sm * Fmm - Fmm * Sm = 0

section OSp22AlgebraicTheorems

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Corrected quadratic Casimir of `osp(2|2)` (fixing both Eq. 4.12 and literal Eq. 8.17):
`C2_corr = 2 S₀² - (S₊ S₋ + S₋ S₊) - 2 J₀² + (1/2)([F⁻₋, F⁺₊] - [F⁻₊, F⁺₋])`. -/
noncomputable def OSp22LieData.C2_corr (L : OSp22LieData A) : A :=
  (2 : ℂ) • (L.S0 * L.S0) - (L.Sp * L.Sm + L.Sm * L.Sp) - (2 : ℂ) • (L.J0 * L.J0) +
  (1 / 2 : ℂ) • (L.Fmm * L.Fpp - L.Fpp * L.Fmm) -
  (1 / 2 : ℂ) • (L.Fmp * L.Fpm - L.Fpm * L.Fmp)

/-- Literal Eq. (8.17) Casimir candidate from the PDF, proved non-central below. -/
def OSp22LieData.C2_PDF (L : OSp22LieData A) : A :=
  L.S0 * ((2 : ℂ) • L.S0 + 1) - L.J0 * ((2 : ℂ) • L.J0 + 1) +
  (2 : ℂ) • (L.Sp * L.Sm) + (2 : ℂ) • (L.Fmm * L.Fpm) - (2 : ℂ) • (L.Fpp * L.Fmp)

omit [Algebra ℂ A] in
private theorem comm_mul_right {X Y Z : A} :
    X * (Y * Z) - (Y * Z) * X = (X * Y - Y * X) * Z + Y * (X * Z - Z * X) := by
  noncomm_ring

omit [Algebra ℂ A] in
private theorem comm_mul_via_anticomm {X Y Z : A} :
    X * (Y * Z) - (Y * Z) * X = (X * Y + Y * X) * Z - Y * (X * Z + Z * X) := by
  noncomm_ring

private theorem comm_smul_right {X Y : A} (c : ℂ) :
    X * (c • Y) - (c • Y) * X = c • (X * Y - Y * X) := by
  rw [mul_smul_comm, smul_mul_assoc, smul_sub]

omit [Algebra ℂ A] in
private theorem comm_sub {X Y Z : A} :
    X * (Y - Z) - (Y - Z) * X = (X * Y - Y * X) - (X * Z - Z * X) := by
  noncomm_ring

omit [Algebra ℂ A] in
private theorem comm_add {X Y Z : A} :
    X * (Y + Z) - (Y + Z) * X = (X * Y - Y * X) + (X * Z - Z * X) := by
  noncomm_ring

/-- **Corrected Casimir Centrality (`[C2_corr, G] = 0`)**:
In any `OSp22LieData A` representation, `C2_corr` commutes with all 8 generators of `osp(2|2)`. -/
theorem OSp22LieData.C2_corr_comm_all (L : OSp22LieData A) :
    (L.J0 * L.C2_corr - L.C2_corr * L.J0 = 0) ∧
    (L.S0 * L.C2_corr - L.C2_corr * L.S0 = 0) ∧
    (L.Sp * L.C2_corr - L.C2_corr * L.Sp = 0) ∧
    (L.Sm * L.C2_corr - L.C2_corr * L.Sm = 0) ∧
    (L.Fpp * L.C2_corr - L.C2_corr * L.Fpp = 0) ∧
    (L.Fpm * L.C2_corr - L.C2_corr * L.Fpm = 0) ∧
    (L.Fmp * L.C2_corr - L.C2_corr * L.Fmp = 0) ∧
    (L.Fmm * L.C2_corr - L.C2_corr * L.Fmm = 0) := by
  have hS0J0 : L.S0 * L.J0 - L.J0 * L.S0 = 0 := by
    rw [← neg_sub, L.J0_S0, neg_zero]
  have hSpJ0 : L.Sp * L.J0 - L.J0 * L.Sp = 0 := by
    rw [← neg_sub, L.J0_Sp, neg_zero]
  have hSmJ0 : L.Sm * L.J0 - L.J0 * L.Sm = 0 := by
    rw [← neg_sub, L.J0_Sm, neg_zero]
  have hSpS0 : L.Sp * L.S0 - L.S0 * L.Sp = -L.Sp := by
    rw [← neg_sub, L.S0_Sp]
  have hSmS0 : L.Sm * L.S0 - L.S0 * L.Sm = L.Sm := by
    rw [← neg_sub, L.S0_Sm, neg_neg]
  have hSmSp : L.Sm * L.Sp - L.Sp * L.Sm = (2 : ℂ) • L.S0 := by
    rw [← neg_sub, L.Sp_Sm, neg_smul, neg_neg]
  have hFppJ0 : L.Fpp * L.J0 - L.J0 * L.Fpp = (-1 / 2 : ℂ) • L.Fpp := by
    rw [← neg_sub, L.J0_Fpp, ← neg_smul]; congr 1; ring
  have hFpmJ0 : L.Fpm * L.J0 - L.J0 * L.Fpm = (-1 / 2 : ℂ) • L.Fpm := by
    rw [← neg_sub, L.J0_Fpm, ← neg_smul]; congr 1; ring
  have hFmpJ0 : L.Fmp * L.J0 - L.J0 * L.Fmp = (1 / 2 : ℂ) • L.Fmp := by
    rw [← neg_sub, L.J0_Fmp, ← neg_smul]; congr 1; ring
  have hFmmJ0 : L.Fmm * L.J0 - L.J0 * L.Fmm = (1 / 2 : ℂ) • L.Fmm := by
    rw [← neg_sub, L.J0_Fmm, ← neg_smul]; congr 1; ring
  have hFppS0 : L.Fpp * L.S0 - L.S0 * L.Fpp = (-1 / 2 : ℂ) • L.Fpp := by
    rw [← neg_sub, L.S0_Fpp, ← neg_smul]; congr 1; ring
  have hFpmS0 : L.Fpm * L.S0 - L.S0 * L.Fpm = (1 / 2 : ℂ) • L.Fpm := by
    rw [← neg_sub, L.S0_Fpm, ← neg_smul]; congr 1; ring
  have hFmpS0 : L.Fmp * L.S0 - L.S0 * L.Fmp = (-1 / 2 : ℂ) • L.Fmp := by
    rw [← neg_sub, L.S0_Fmp, ← neg_smul]; congr 1; ring
  have hFmmS0 : L.Fmm * L.S0 - L.S0 * L.Fmm = (1 / 2 : ℂ) • L.Fmm := by
    rw [← neg_sub, L.S0_Fmm, ← neg_smul]; congr 1; ring
  have hFpmSp : L.Fpm * L.Sp - L.Sp * L.Fpm = L.Fpp := by
    rw [← neg_sub, L.Sp_Fpm, neg_neg]
  have hFmmSp : L.Fmm * L.Sp - L.Sp * L.Fmm = L.Fmp := by
    rw [← neg_sub, L.Sp_Fmm, neg_neg]
  have hFppSp : L.Fpp * L.Sp - L.Sp * L.Fpp = 0 := by
    rw [← neg_sub, L.Sp_Fpp, neg_zero]
  have hFmpSp : L.Fmp * L.Sp - L.Sp * L.Fmp = 0 := by
    rw [← neg_sub, L.Sp_Fmp, neg_zero]
  have hFppSm : L.Fpp * L.Sm - L.Sm * L.Fpp = -L.Fpm := by
    rw [← neg_sub, L.Sm_Fpp]
  have hFmpSm : L.Fmp * L.Sm - L.Sm * L.Fmp = -L.Fmm := by
    rw [← neg_sub, L.Sm_Fmp]
  have hFpmSm : L.Fpm * L.Sm - L.Sm * L.Fpm = 0 := by
    rw [← neg_sub, L.Sm_Fpm, neg_zero]
  have hFmmSm : L.Fmm * L.Sm - L.Sm * L.Fmm = 0 := by
    rw [← neg_sub, L.Sm_Fmm, neg_zero]
  have hFpp_Fmm : L.Fpp * L.Fmm + L.Fmm * L.Fpp = (2 : ℂ) • L.S0 - (2 : ℂ) • L.J0 := by
    rw [add_comm, L.Fmm_Fpp]
  have hFmp_Fpm : L.Fmp * L.Fpm + L.Fpm * L.Fmp = (2 : ℂ) • L.S0 + (2 : ℂ) • L.J0 := by
    rw [add_comm, L.Fpm_Fmp]
  have hFpm_Fmm : L.Fpm * L.Fmm + L.Fmm * L.Fpm = (2 : ℂ) • L.Sm := by
    rw [add_comm, L.Fmm_Fpm]
  have hFpp_Fmp : L.Fpp * L.Fmp + L.Fmp * L.Fpp = (2 : ℂ) • L.Sp := by
    rw [add_comm, L.Fmp_Fpp]
  have hFmp_Fmm : L.Fmp * L.Fmm + L.Fmm * L.Fmp = 0 := by
    rw [add_comm, L.Fmm_Fmp]
  have hFpm_Fpp : L.Fpm * L.Fpp + L.Fpp * L.Fpm = 0 := by
    rw [add_comm, L.Fpp_Fpm]
  have hFpp_Fpp : L.Fpp * L.Fpp + L.Fpp * L.Fpp = 0 := by rw [L.Fpp_sq, add_zero]
  have hFpm_Fpm : L.Fpm * L.Fpm + L.Fpm * L.Fpm = 0 := by rw [L.Fpm_sq, add_zero]
  have hFmp_Fmp : L.Fmp * L.Fmp + L.Fmp * L.Fmp = 0 := by rw [L.Fmp_sq, add_zero]
  have hFmm_Fmm : L.Fmm * L.Fmm + L.Fmm * L.Fmm = 0 := by rw [L.Fmm_sq, add_zero]
  have rS0Fpp : L.S0 * L.Fpp = L.Fpp * L.S0 + (1 / 2 : ℂ) • L.Fpp :=
    (sub_eq_iff_eq_add.mp L.S0_Fpp).trans (add_comm _ _)
  have rS0Fpm : L.S0 * L.Fpm = L.Fpm * L.S0 + (-1 / 2 : ℂ) • L.Fpm :=
    (sub_eq_iff_eq_add.mp L.S0_Fpm).trans (add_comm _ _)
  have rS0Fmp : L.S0 * L.Fmp = L.Fmp * L.S0 + (1 / 2 : ℂ) • L.Fmp :=
    (sub_eq_iff_eq_add.mp L.S0_Fmp).trans (add_comm _ _)
  have rS0Fmm : L.S0 * L.Fmm = L.Fmm * L.S0 + (-1 / 2 : ℂ) • L.Fmm :=
    (sub_eq_iff_eq_add.mp L.S0_Fmm).trans (add_comm _ _)
  have rJ0Fpp : L.J0 * L.Fpp = L.Fpp * L.J0 + (1 / 2 : ℂ) • L.Fpp :=
    (sub_eq_iff_eq_add.mp L.J0_Fpp).trans (add_comm _ _)
  have rJ0Fpm : L.J0 * L.Fpm = L.Fpm * L.J0 + (1 / 2 : ℂ) • L.Fpm :=
    (sub_eq_iff_eq_add.mp L.J0_Fpm).trans (add_comm _ _)
  have rJ0Fmp : L.J0 * L.Fmp = L.Fmp * L.J0 + (-1 / 2 : ℂ) • L.Fmp :=
    (sub_eq_iff_eq_add.mp L.J0_Fmp).trans (add_comm _ _)
  have rJ0Fmm : L.J0 * L.Fmm = L.Fmm * L.J0 + (-1 / 2 : ℂ) • L.Fmm :=
    (sub_eq_iff_eq_add.mp L.J0_Fmm).trans (add_comm _ _)
  have rSpFpm : L.Sp * L.Fpm = L.Fpm * L.Sp - L.Fpp := by
    have h := sub_eq_iff_eq_add.mp L.Sp_Fpm
    rw [h]; noncomm_ring
  have rSpFmm : L.Sp * L.Fmm = L.Fmm * L.Sp - L.Fmp := by
    have h := sub_eq_iff_eq_add.mp L.Sp_Fmm
    rw [h]; noncomm_ring
  have rSmFpp : L.Sm * L.Fpp = L.Fpp * L.Sm + L.Fpm :=
    (sub_eq_iff_eq_add.mp L.Sm_Fpp).trans (add_comm _ _)
  have rSmFmp : L.Sm * L.Fmp = L.Fmp * L.Sm + L.Fmm :=
    (sub_eq_iff_eq_add.mp L.Sm_Fmp).trans (add_comm _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold OSp22LieData.C2_corr
    simp only [comm_sub, comm_add, comm_smul_right, comm_mul_right,
      L.J0_S0, L.J0_Sp, L.J0_Sm, sub_self, L.J0_Fmm, L.J0_Fpp, L.J0_Fmp, L.J0_Fpm]
    simp only [zero_mul, mul_zero, add_zero, smul_zero, sub_zero, smul_mul_assoc, mul_smul_comm]
    norm_num
    try abel
  · unfold OSp22LieData.C2_corr
    simp only [comm_sub, comm_add, comm_smul_right, comm_mul_right,
      hS0J0, L.S0_Sp, L.S0_Sm, sub_self, L.S0_Fmm, L.S0_Fpp, L.S0_Fmp, L.S0_Fpm]
    simp only [zero_mul, mul_zero, add_zero, smul_zero, sub_zero, smul_mul_assoc, mul_smul_comm]
    try norm_num
    try abel
  · unfold OSp22LieData.C2_corr
    simp only [comm_sub, comm_add, comm_smul_right, comm_mul_right,
      hSpJ0, hSpS0, L.Sp_Sm, L.Sp_Fmm, L.Sp_Fpp, L.Sp_Fmp, L.Sp_Fpm]
    simp only [zero_mul, mul_zero, add_zero, smul_zero, sub_zero, smul_mul_assoc, mul_smul_comm]
    simp only [mul_sub, sub_mul, smul_add, smul_sub]
    try norm_num
    try abel
  · unfold OSp22LieData.C2_corr
    simp only [comm_sub, comm_add, comm_smul_right, comm_mul_right,
      hSmJ0, hSmS0, hSmSp, L.Sm_Fmm, L.Sm_Fpp, L.Sm_Fmp, L.Sm_Fpm]
    simp only [zero_mul, mul_zero, add_zero, smul_zero, sub_zero, smul_mul_assoc, mul_smul_comm]
    simp only [mul_sub, sub_mul, smul_add, smul_sub]
    try norm_num
    try abel
  · unfold OSp22LieData.C2_corr
    simp only [comm_sub, comm_add, comm_smul_right]
    rw [comm_mul_right (X := L.Fpp) (Y := L.S0),
        comm_mul_right (X := L.Fpp) (Y := L.Sp),
        comm_mul_right (X := L.Fpp) (Y := L.Sm),
        comm_mul_right (X := L.Fpp) (Y := L.J0),
        comm_mul_via_anticomm (X := L.Fpp) (Y := L.Fmm) (Z := L.Fpp),
        comm_mul_via_anticomm (X := L.Fpp) (Y := L.Fpp) (Z := L.Fmm),
        comm_mul_via_anticomm (X := L.Fpp) (Y := L.Fmp) (Z := L.Fpm),
        comm_mul_via_anticomm (X := L.Fpp) (Y := L.Fpm) (Z := L.Fmp)]
    rw [hFppS0, hFppSp, hFppSm, hFppJ0, hFpp_Fmm, hFpp_Fpp, hFpp_Fmp, L.Fpp_Fpm]
    simp only [zero_mul, mul_zero, add_zero, sub_zero, mul_neg, neg_mul,
      add_mul, mul_add, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [rS0Fpp, rJ0Fpp, rSpFpm]
    simp only [smul_add, smul_sub, smul_smul]
    norm_num
    try abel
  · unfold OSp22LieData.C2_corr
    simp only [comm_sub, comm_add, comm_smul_right]
    rw [comm_mul_right (X := L.Fpm) (Y := L.S0),
        comm_mul_right (X := L.Fpm) (Y := L.Sp),
        comm_mul_right (X := L.Fpm) (Y := L.Sm),
        comm_mul_right (X := L.Fpm) (Y := L.J0),
        comm_mul_via_anticomm (X := L.Fpm) (Y := L.Fmm) (Z := L.Fpp),
        comm_mul_via_anticomm (X := L.Fpm) (Y := L.Fpp) (Z := L.Fmm),
        comm_mul_via_anticomm (X := L.Fpm) (Y := L.Fmp) (Z := L.Fpm),
        comm_mul_via_anticomm (X := L.Fpm) (Y := L.Fpm) (Z := L.Fmp)]
    rw [hFpmS0, hFpmSp, hFpmSm, hFpmJ0, hFpm_Fmm, hFpm_Fpp, L.Fpm_Fmp, hFpm_Fpm]
    simp only [zero_mul, mul_zero, add_zero, sub_zero, mul_neg, neg_mul,
      add_mul, mul_add, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [rS0Fpm, rJ0Fpm, rSmFpp]
    simp only [smul_add, smul_sub, smul_smul]
    norm_num
    try abel
  · unfold OSp22LieData.C2_corr
    simp only [comm_sub, comm_add, comm_smul_right]
    rw [comm_mul_right (X := L.Fmp) (Y := L.S0),
        comm_mul_right (X := L.Fmp) (Y := L.Sp),
        comm_mul_right (X := L.Fmp) (Y := L.Sm),
        comm_mul_right (X := L.Fmp) (Y := L.J0),
        comm_mul_via_anticomm (X := L.Fmp) (Y := L.Fmm) (Z := L.Fpp),
        comm_mul_via_anticomm (X := L.Fmp) (Y := L.Fpp) (Z := L.Fmm),
        comm_mul_via_anticomm (X := L.Fmp) (Y := L.Fmp) (Z := L.Fpm),
        comm_mul_via_anticomm (X := L.Fmp) (Y := L.Fpm) (Z := L.Fmp)]
    rw [hFmpS0, hFmpSp, hFmpSm, hFmpJ0, hFmp_Fmm, L.Fmp_Fpp, hFmp_Fmp, hFmp_Fpm]
    simp only [zero_mul, mul_zero, add_zero, sub_zero, mul_neg, neg_mul,
      add_mul, mul_add, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [rS0Fmp, rJ0Fmp, rSpFmm]
    simp only [smul_add, smul_sub, smul_smul]
    norm_num
    try abel
  · unfold OSp22LieData.C2_corr
    simp only [comm_sub, comm_add, comm_smul_right]
    rw [comm_mul_right (X := L.Fmm) (Y := L.S0),
        comm_mul_right (X := L.Fmm) (Y := L.Sp),
        comm_mul_right (X := L.Fmm) (Y := L.Sm),
        comm_mul_right (X := L.Fmm) (Y := L.J0),
        comm_mul_via_anticomm (X := L.Fmm) (Y := L.Fmm) (Z := L.Fpp),
        comm_mul_via_anticomm (X := L.Fmm) (Y := L.Fpp) (Z := L.Fmm),
        comm_mul_via_anticomm (X := L.Fmm) (Y := L.Fmp) (Z := L.Fpm),
        comm_mul_via_anticomm (X := L.Fmm) (Y := L.Fpm) (Z := L.Fmp)]
    rw [hFmmS0, hFmmSp, hFmmSm, hFmmJ0, hFmm_Fmm, L.Fmm_Fpp, L.Fmm_Fmp, L.Fmm_Fpm]
    simp only [zero_mul, mul_zero, add_zero, sub_zero, mul_neg, neg_mul,
      add_mul, mul_add, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [rS0Fmm, rJ0Fmm, rSmFmp]
    simp only [smul_add, smul_sub, smul_smul]
    norm_num
    abel

/-- `N=2` Super-Virasoro central-charge vanishing on the `osp(2|2)` wedge (`m ∈ {-1, 0, 1}`,
`r ∈ {-1/2, 1/2}`, `U(1)` mode `0`) (App. A.3, Eq. 8.24). -/
theorem n2_superVirasoro_central_charge_vanishes (c : ℂ) :
    (∀ m : ℤ, m = -1 ∨ m = 0 ∨ m = 1 → (c / 12) * ((m : ℂ) ^ 3 - m) = 0) ∧
    ((c / 3) * (0 : ℂ) = 0) ∧
    (∀ r : ℂ, r = -1 / 2 ∨ r = 1 / 2 → (c / 12) * (4 * r ^ 2 - 1) = 0) := by
  refine ⟨?_, by ring, ?_⟩
  · intro m hm
    rcases hm with rfl | rfl | rfl <;> norm_num
  · intro r hr
    rcases hr with rfl | rfl <;> norm_num

/-- **Corrected Anomaly-Free `N=2` Super-Virasoro Identification** (fixing literal Eq. 8.23):
`L₀ = S₀`, `L₁ = S₋`, `L₋₁ = S₊`, `J₀^{Vir} = 2 J₀`,
`G⁺_{+1/2} = F⁺₋`, `G⁺_{-1/2} = F⁺₊`, `G⁻_{+1/2} = F⁻₋`, `G⁻_{-1/2} = F⁻₊`
satisfies all 13+ Eq. (8.24) NS-sector super-Virasoro brackets. -/
theorem OSp22LieData.n2_superVirasoro_corrected_isomorphism (L : OSp22LieData A) :
    let L0 := L.S0
    let L1 := L.Sm
    let Lm1 := L.Sp
    let JVir := (2 : ℂ) • L.J0
    let Gp_half := L.Fpm
    let Gp_mhalf := L.Fpp
    let Gm_half := L.Fmm
    let Gm_mhalf := L.Fmp
    (L1 * Lm1 - Lm1 * L1 = (2 : ℂ) • L0) ∧
    (L0 * L1 - L1 * L0 = -L1) ∧
    (L0 * Lm1 - Lm1 * L0 = Lm1) ∧
    (L0 * Gp_half - Gp_half * L0 = (-1 / 2 : ℂ) • Gp_half) ∧
    (L0 * Gp_mhalf - Gp_mhalf * L0 = (1 / 2 : ℂ) • Gp_mhalf) ∧
    (L1 * Gp_mhalf - Gp_mhalf * L1 = Gp_half) ∧
    (Lm1 * Gp_half - Gp_half * Lm1 = -Gp_mhalf) ∧
    (L1 * Gp_half - Gp_half * L1 = 0) ∧
    (Lm1 * Gp_mhalf - Gp_mhalf * Lm1 = 0) ∧
    (L0 * Gm_half - Gm_half * L0 = (-1 / 2 : ℂ) • Gm_half) ∧
    (L0 * Gm_mhalf - Gm_mhalf * L0 = (1 / 2 : ℂ) • Gm_mhalf) ∧
    (L1 * Gm_mhalf - Gm_mhalf * L1 = Gm_half) ∧
    (Lm1 * Gm_half - Gm_half * Lm1 = -Gm_mhalf) ∧
    (JVir * Gp_half - Gp_half * JVir = Gp_half) ∧
    (JVir * Gp_mhalf - Gp_mhalf * JVir = Gp_mhalf) ∧
    (JVir * Gm_half - Gm_half * JVir = -Gm_half) ∧
    (JVir * Gm_mhalf - Gm_mhalf * JVir = -Gm_mhalf) ∧
    (Gp_half * Gm_mhalf + Gm_mhalf * Gp_half = (2 : ℂ) • L0 + JVir) ∧
    (Gp_mhalf * Gm_half + Gm_half * Gp_mhalf = (2 : ℂ) • L0 - JVir) ∧
    (Gp_half * Gm_half + Gm_half * Gp_half = (2 : ℂ) • L1) ∧
    (Gp_mhalf * Gm_mhalf + Gm_mhalf * Gp_mhalf = (2 : ℂ) • Lm1) := by
  dsimp only
  refine ⟨?_, L.S0_Sm, L.S0_Sp, L.S0_Fpm, L.S0_Fpp, L.Sm_Fpp, L.Sp_Fpm, L.Sm_Fpm, L.Sp_Fpp,
    L.S0_Fmm, L.S0_Fmp, L.Sm_Fmp, L.Sp_Fmm, ?_, ?_, ?_, ?_,
    L.Fpm_Fmp, ?_, ?_, ?_⟩
  · rw [← neg_sub, L.Sp_Sm, neg_smul, neg_neg]
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, L.J0_Fpm, smul_smul]; norm_num
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, L.J0_Fpp, smul_smul]; norm_num
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, L.J0_Fmm, smul_smul]; norm_num
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, L.J0_Fmp, smul_smul]; norm_num
  · rw [add_comm, L.Fmm_Fpp]
  · rw [add_comm, L.Fmm_Fpm]
  · rw [add_comm, L.Fmp_Fpp]

end OSp22AlgebraicTheorems

/-! ### Oscillator Realization & `OSpMat 1 1 ℂ` Supermatrix Realization of `osp(2|2)` -/

section OSp22Realizations

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Oscillator realization `OSp22Oscillator` constructed from `SuperHeisenbergSurface 1 1 A`
(Eq. 4.6–4.11, correcting Eq. 4.10's sign typo to `[S0, F^q_p] = +(p/2) F^q_p`). -/
noncomputable def SuperHeisenbergSurface.toOSp22 (S : SuperHeisenbergSurface 1 1 A) : OSp22LieData A where
  J0 := (1 / 2 : ℂ) • (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A))
  S0 := (1 / 2 : ℂ) • (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A))
  Sp := (1 / 2 : ℂ) • (S.bdag 0 * S.bdag 0)
  Sm := (1 / 2 : ℂ) • (S.b 0 * S.b 0)
  Fpp := S.bdag 0 * S.cdag 0
  Fpm := S.b 0 * S.cdag 0
  Fmp := S.bdag 0 * S.c 0
  Fmm := S.b 0 * S.c 0
  S0_Sp := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
    have hcalc : (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) * (S.bdag 0 * S.bdag 0) -
        (S.bdag 0 * S.bdag 0) * (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) =
        (2 : ℂ) • (S.bdag 0 * S.bdag 0) := by
      calc (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) * (S.bdag 0 * S.bdag 0) -
            (S.bdag 0 * S.bdag 0) * (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A))
          = S.bdag 0 * (S.b 0 * S.bdag 0) * S.bdag 0 -
            S.bdag 0 * S.bdag 0 * S.bdag 0 * S.b 0 := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
              noncomm_ring
        _ = S.bdag 0 * (S.bdag 0 * S.b 0 + 1) * S.bdag 0 -
            S.bdag 0 * S.bdag 0 * S.bdag 0 * S.b 0 := by rw [hbd]
        _ = S.bdag 0 * S.bdag 0 * (S.b 0 * S.bdag 0) + S.bdag 0 * S.bdag 0 -
            S.bdag 0 * S.bdag 0 * S.bdag 0 * S.b 0 := by noncomm_ring
        _ = S.bdag 0 * S.bdag 0 * (S.bdag 0 * S.b 0 + 1) + S.bdag 0 * S.bdag 0 -
            S.bdag 0 * S.bdag 0 * S.bdag 0 * S.b 0 := by rw [hbd]
        _ = S.bdag 0 * S.bdag 0 + S.bdag 0 * S.bdag 0 := by noncomm_ring
        _ = (2 : ℂ) • (S.bdag 0 * S.bdag 0) := (two_smul ℂ _).symm
    rw [hcalc, smul_smul]; norm_num
  S0_Sm := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
    have hcalc : (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) * (S.b 0 * S.b 0) -
        (S.b 0 * S.b 0) * (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) =
        (-2 : ℂ) • (S.b 0 * S.b 0) := by
      calc (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) * (S.b 0 * S.b 0) -
            (S.b 0 * S.b 0) * (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A))
          = S.bdag 0 * S.b 0 * S.b 0 * S.b 0 -
            S.b 0 * (S.b 0 * S.bdag 0) * S.b 0 := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
              noncomm_ring
        _ = S.bdag 0 * S.b 0 * S.b 0 * S.b 0 -
            S.b 0 * (S.bdag 0 * S.b 0 + 1) * S.b 0 := by rw [hbd]
        _ = S.bdag 0 * S.b 0 * S.b 0 * S.b 0 -
            (S.b 0 * S.bdag 0) * S.b 0 * S.b 0 - S.b 0 * S.b 0 := by noncomm_ring
        _ = S.bdag 0 * S.b 0 * S.b 0 * S.b 0 -
            (S.bdag 0 * S.b 0 + 1) * S.b 0 * S.b 0 - S.b 0 * S.b 0 := by rw [hbd]
        _ = -(S.b 0 * S.b 0 + S.b 0 * S.b 0) := by noncomm_ring
        _ = (-2 : ℂ) • (S.b 0 * S.b 0) := by rw [← two_smul ℂ, ← neg_smul]
    rw [hcalc, smul_smul]; norm_num
  Sp_Sm := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
    have hcalc : (S.bdag 0 * S.bdag 0) * (S.b 0 * S.b 0) -
        (S.b 0 * S.b 0) * (S.bdag 0 * S.bdag 0) =
        (-4 : ℂ) • (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) := by
      have h1 : (S.b 0 * S.b 0) * (S.bdag 0 * S.bdag 0) =
          S.b 0 * (S.b 0 * S.bdag 0) * S.bdag 0 := by noncomm_ring
      rw [h1, hbd]
      have h2 : S.b 0 * (S.bdag 0 * S.b 0 + 1) * S.bdag 0 =
          (S.b 0 * S.bdag 0) * (S.b 0 * S.bdag 0) + S.b 0 * S.bdag 0 := by noncomm_ring
      rw [h2, hbd]
      have h3 : (S.bdag 0 * S.b 0 + 1) * (S.bdag 0 * S.b 0 + 1) + (S.bdag 0 * S.b 0 + 1) =
          S.bdag 0 * (S.b 0 * S.bdag 0) * S.b 0 +
            (3 : ℕ) • (S.bdag 0 * S.b 0) + (2 : ℕ) • (1 : A) := by
        noncomm_ring
      rw [h3, hbd]
      have h4 : S.bdag 0 * (S.bdag 0 * S.b 0 + 1) * S.b 0 +
            (3 : ℕ) • (S.bdag 0 * S.b 0) + (2 : ℕ) • (1 : A) =
          S.bdag 0 * S.bdag 0 * (S.b 0 * S.b 0) +
            (4 : ℕ) • (S.bdag 0 * S.b 0) + (2 : ℕ) • (1 : A) := by
        noncomm_ring
      rw [h4, neg_smul, smul_add, smul_smul]
      rw [← Nat.cast_smul_eq_nsmul ℂ 4, ← Nat.cast_smul_eq_nsmul ℂ 2]
      have h4c : ((4 : ℂ) * (1 / 2 : ℂ)) • (1 : A) = (2 : ℂ) • (1 : A) := by
        rw [show (4 : ℂ) * (1 / 2 : ℂ) = (2 : ℂ) by norm_num]
      rw [h4c]
      abel
    rw [hcalc, smul_smul, smul_smul]
    congr 1
    norm_num
  J0_S0 := by
    have h1 := S.b_c_comm 0 0
    have h2 := S.b_cdag_comm 0 0
    have h3 := S.bdag_c_comm 0 0
    have h4 := S.bdag_cdag_comm 0 0
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
    have hzero : (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) *
          (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) -
        (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) *
          (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) = 0 := by
      have hcomm : S.cdag 0 * S.c 0 * (S.bdag 0 * S.b 0) =
          S.bdag 0 * S.b 0 * (S.cdag 0 * S.c 0) := by
        calc S.cdag 0 * S.c 0 * (S.bdag 0 * S.b 0)
            = S.cdag 0 * (S.c 0 * S.bdag 0) * S.b 0 := by noncomm_ring
          _ = S.cdag 0 * (S.bdag 0 * S.c 0) * S.b 0 := by rw [← h3]
          _ = (S.cdag 0 * S.bdag 0) * (S.c 0 * S.b 0) := by noncomm_ring
          _ = (S.bdag 0 * S.cdag 0) * (S.b 0 * S.c 0) := by rw [← h4, ← h1]
          _ = S.bdag 0 * (S.cdag 0 * S.b 0) * S.c 0 := by noncomm_ring
          _ = S.bdag 0 * (S.b 0 * S.cdag 0) * S.c 0 := by rw [← h2]
          _ = S.bdag 0 * S.b 0 * (S.cdag 0 * S.c 0) := by noncomm_ring
      simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, hcomm, smul_add, smul_sub, smul_smul]
      norm_num
      abel
    rw [hzero, smul_zero]
  J0_Sp := by
    have h3 := S.bdag_c_comm 0 0; have h4 := S.bdag_cdag_comm 0 0
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
    have hzero : (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) * (S.bdag 0 * S.bdag 0) -
        (S.bdag 0 * S.bdag 0) * (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) = 0 := by
      have hcomm : S.cdag 0 * S.c 0 * (S.bdag 0 * S.bdag 0) =
          S.bdag 0 * S.bdag 0 * (S.cdag 0 * S.c 0) := by
        calc S.cdag 0 * S.c 0 * (S.bdag 0 * S.bdag 0)
            = S.cdag 0 * (S.c 0 * S.bdag 0) * S.bdag 0 := by noncomm_ring
          _ = S.cdag 0 * (S.bdag 0 * S.c 0) * S.bdag 0 := by rw [← h3]
          _ = (S.cdag 0 * S.bdag 0) * (S.c 0 * S.bdag 0) := by noncomm_ring
          _ = (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.c 0) := by rw [← h4, ← h3]
          _ = S.bdag 0 * (S.cdag 0 * S.bdag 0) * S.c 0 := by noncomm_ring
          _ = S.bdag 0 * (S.bdag 0 * S.cdag 0) * S.c 0 := by rw [← h4]
          _ = S.bdag 0 * S.bdag 0 * (S.cdag 0 * S.c 0) := by noncomm_ring
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]
      abel
    rw [hzero, smul_zero]
  J0_Sm := by
    have h1 := S.b_c_comm 0 0; have h2 := S.b_cdag_comm 0 0
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
    have hzero : (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) * (S.b 0 * S.b 0) -
        (S.b 0 * S.b 0) * (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) = 0 := by
      have hcomm : S.cdag 0 * S.c 0 * (S.b 0 * S.b 0) =
          S.b 0 * S.b 0 * (S.cdag 0 * S.c 0) := by
        calc S.cdag 0 * S.c 0 * (S.b 0 * S.b 0)
            = S.cdag 0 * (S.c 0 * S.b 0) * S.b 0 := by noncomm_ring
          _ = S.cdag 0 * (S.b 0 * S.c 0) * S.b 0 := by rw [← h1]
          _ = (S.cdag 0 * S.b 0) * (S.c 0 * S.b 0) := by noncomm_ring
          _ = (S.b 0 * S.cdag 0) * (S.b 0 * S.c 0) := by rw [← h2, ← h1]
          _ = S.b 0 * (S.cdag 0 * S.b 0) * S.c 0 := by noncomm_ring
          _ = S.b 0 * (S.b 0 * S.cdag 0) * S.c 0 := by rw [← h2]
          _ = S.b 0 * S.b 0 * (S.cdag 0 * S.c 0) := by noncomm_ring
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]
      abel
    rw [hzero, smul_zero]
  Fpp_sq := by
    have hdd : S.cdag 0 * S.cdag 0 = 0 := by
      have h := S.cdag_cdag_anticomm 0 0; rw [← two_smul ℂ] at h
      exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) (h.trans (smul_zero (2 : ℂ)).symm)
    calc (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.cdag 0)
        = S.bdag 0 * (S.cdag 0 * S.bdag 0) * S.cdag 0 := by noncomm_ring
      _ = S.bdag 0 * (S.bdag 0 * S.cdag 0) * S.cdag 0 := by rw [← S.bdag_cdag_comm 0 0]
      _ = S.bdag 0 * S.bdag 0 * (S.cdag 0 * S.cdag 0) := by noncomm_ring
      _ = 0 := by rw [hdd, mul_zero]
  Fpm_sq := by
    have hdd : S.cdag 0 * S.cdag 0 = 0 := by
      have h := S.cdag_cdag_anticomm 0 0; rw [← two_smul ℂ] at h
      exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) (h.trans (smul_zero (2 : ℂ)).symm)
    calc (S.b 0 * S.cdag 0) * (S.b 0 * S.cdag 0)
        = S.b 0 * (S.cdag 0 * S.b 0) * S.cdag 0 := by noncomm_ring
      _ = S.b 0 * (S.b 0 * S.cdag 0) * S.cdag 0 := by rw [← S.b_cdag_comm 0 0]
      _ = S.b 0 * S.b 0 * (S.cdag 0 * S.cdag 0) := by noncomm_ring
      _ = 0 := by rw [hdd, mul_zero]
  Fmp_sq := by
    have hcc : S.c 0 * S.c 0 = 0 := by
      have h := S.cc_anticomm 0 0; rw [← two_smul ℂ] at h
      exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) (h.trans (smul_zero (2 : ℂ)).symm)
    calc (S.bdag 0 * S.c 0) * (S.bdag 0 * S.c 0)
        = S.bdag 0 * (S.c 0 * S.bdag 0) * S.c 0 := by noncomm_ring
      _ = S.bdag 0 * (S.bdag 0 * S.c 0) * S.c 0 := by rw [← S.bdag_c_comm 0 0]
      _ = S.bdag 0 * S.bdag 0 * (S.c 0 * S.c 0) := by noncomm_ring
      _ = 0 := by rw [hcc, mul_zero]
  Fmm_sq := by
    have hcc : S.c 0 * S.c 0 = 0 := by
      have h := S.cc_anticomm 0 0; rw [← two_smul ℂ] at h
      exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) (h.trans (smul_zero (2 : ℂ)).symm)
    calc (S.b 0 * S.c 0) * (S.b 0 * S.c 0)
        = S.b 0 * (S.c 0 * S.b 0) * S.c 0 := by noncomm_ring
      _ = S.b 0 * (S.b 0 * S.c 0) * S.c 0 := by rw [← S.b_c_comm 0 0]
      _ = S.b 0 * S.b 0 * (S.c 0 * S.c 0) := by noncomm_ring
      _ = 0 := by rw [hcc, mul_zero]
  Fmm_Fpp := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    have hcd : S.c 0 * S.cdag 0 = 1 - S.cdag 0 * S.c 0 :=
      eq_sub_of_add_eq (by simpa using S.c_cdag_anticomm 0 0)
    have h1 : (S.b 0 * S.c 0) * (S.bdag 0 * S.cdag 0) =
        (S.b 0 * S.bdag 0) * (S.c 0 * S.cdag 0) := by
      calc (S.b 0 * S.c 0) * (S.bdag 0 * S.cdag 0)
          = S.b 0 * (S.c 0 * S.bdag 0) * S.cdag 0 := by noncomm_ring
        _ = S.b 0 * (S.bdag 0 * S.c 0) * S.cdag 0 := by rw [← S.bdag_c_comm 0 0]
        _ = (S.b 0 * S.bdag 0) * (S.c 0 * S.cdag 0) := by noncomm_ring
    have h2 : (S.bdag 0 * S.cdag 0) * (S.b 0 * S.c 0) =
        (S.bdag 0 * S.b 0) * (S.cdag 0 * S.c 0) := by
      calc (S.bdag 0 * S.cdag 0) * (S.b 0 * S.c 0)
          = S.bdag 0 * (S.cdag 0 * S.b 0) * S.c 0 := by noncomm_ring
        _ = S.bdag 0 * (S.b 0 * S.cdag 0) * S.c 0 := by rw [← S.b_cdag_comm 0 0]
        _ = (S.bdag 0 * S.b 0) * (S.cdag 0 * S.c 0) := by noncomm_ring
    calc (S.b 0 * S.c 0) * (S.bdag 0 * S.cdag 0) + (S.bdag 0 * S.cdag 0) * (S.b 0 * S.c 0)
        = (S.bdag 0 * S.b 0 + 1) * (1 - S.cdag 0 * S.c 0) +
          (S.bdag 0 * S.b 0) * (S.cdag 0 * S.c 0) := by rw [h1, h2, hbd, hcd]
      _ = S.bdag 0 * S.b 0 - S.cdag 0 * S.c 0 + 1 := by noncomm_ring
      _ = (2 : ℂ) • ((1 / 2 : ℂ) • (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A))) -
          (2 : ℂ) • ((1 / 2 : ℂ) • (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A))) := by
            have hhalf : (1 / 2 : ℂ) • (1 : A) + (1 / 2 : ℂ) • (1 : A) = (1 : A) := by
              rw [← add_smul]; norm_num
            simp only [smul_add, smul_sub, smul_smul,
              show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
              show (2 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = (1 / 2 : ℂ) by norm_num,
              one_smul]
            have hsplit : S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A) -
                (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) =
                S.bdag 0 * S.b 0 - S.cdag 0 * S.c 0 +
                  ((1 / 2 : ℂ) • (1 : A) + (1 / 2 : ℂ) • (1 : A)) := by abel
            rw [hsplit, hhalf]
  Fpm_Fmp := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    have hcd : S.c 0 * S.cdag 0 = 1 - S.cdag 0 * S.c 0 :=
      eq_sub_of_add_eq (by simpa using S.c_cdag_anticomm 0 0)
    have h1 : (S.b 0 * S.cdag 0) * (S.bdag 0 * S.c 0) =
        (S.b 0 * S.bdag 0) * (S.cdag 0 * S.c 0) := by
      calc (S.b 0 * S.cdag 0) * (S.bdag 0 * S.c 0)
          = S.b 0 * (S.cdag 0 * S.bdag 0) * S.c 0 := by noncomm_ring
        _ = S.b 0 * (S.bdag 0 * S.cdag 0) * S.c 0 := by rw [← S.bdag_cdag_comm 0 0]
        _ = (S.b 0 * S.bdag 0) * (S.cdag 0 * S.c 0) := by noncomm_ring
    have h2 : (S.bdag 0 * S.c 0) * (S.b 0 * S.cdag 0) =
        (S.bdag 0 * S.b 0) * (S.c 0 * S.cdag 0) := by
      calc (S.bdag 0 * S.c 0) * (S.b 0 * S.cdag 0)
          = S.bdag 0 * (S.c 0 * S.b 0) * S.cdag 0 := by noncomm_ring
        _ = S.bdag 0 * (S.b 0 * S.c 0) * S.cdag 0 := by rw [← S.b_c_comm 0 0]
        _ = (S.bdag 0 * S.b 0) * (S.c 0 * S.cdag 0) := by noncomm_ring
    calc (S.b 0 * S.cdag 0) * (S.bdag 0 * S.c 0) + (S.bdag 0 * S.c 0) * (S.b 0 * S.cdag 0)
        = (S.bdag 0 * S.b 0 + 1) * (S.cdag 0 * S.c 0) +
          (S.bdag 0 * S.b 0) * (1 - S.cdag 0 * S.c 0) := by rw [h1, h2, hbd, hcd]
      _ = S.bdag 0 * S.b 0 + S.cdag 0 * S.c 0 := by noncomm_ring
      _ = (2 : ℂ) • ((1 / 2 : ℂ) • (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A))) +
          (2 : ℂ) • ((1 / 2 : ℂ) • (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A))) := by
            simp only [smul_add, smul_sub, smul_smul]
            norm_num
  Fmm_Fpm := by
    have hcd : S.c 0 * S.cdag 0 + S.cdag 0 * S.c 0 = 1 := by simpa using S.c_cdag_anticomm 0 0
    have h1 : (S.b 0 * S.c 0) * (S.b 0 * S.cdag 0) = (S.b 0 * S.b 0) * (S.c 0 * S.cdag 0) := by
      calc (S.b 0 * S.c 0) * (S.b 0 * S.cdag 0)
          = S.b 0 * (S.c 0 * S.b 0) * S.cdag 0 := by noncomm_ring
        _ = S.b 0 * (S.b 0 * S.c 0) * S.cdag 0 := by rw [← S.b_c_comm 0 0]
        _ = (S.b 0 * S.b 0) * (S.c 0 * S.cdag 0) := by noncomm_ring
    have h2 : (S.b 0 * S.cdag 0) * (S.b 0 * S.c 0) = (S.b 0 * S.b 0) * (S.cdag 0 * S.c 0) := by
      calc (S.b 0 * S.cdag 0) * (S.b 0 * S.c 0)
          = S.b 0 * (S.cdag 0 * S.b 0) * S.c 0 := by noncomm_ring
        _ = S.b 0 * (S.b 0 * S.cdag 0) * S.c 0 := by rw [← S.b_cdag_comm 0 0]
        _ = (S.b 0 * S.b 0) * (S.cdag 0 * S.c 0) := by noncomm_ring
    calc (S.b 0 * S.c 0) * (S.b 0 * S.cdag 0) + (S.b 0 * S.cdag 0) * (S.b 0 * S.c 0)
        = (S.b 0 * S.b 0) * (S.c 0 * S.cdag 0 + S.cdag 0 * S.c 0) := by rw [h1, h2, mul_add]
      _ = S.b 0 * S.b 0 := by rw [hcd, mul_one]
      _ = (2 : ℂ) • ((1 / 2 : ℂ) • (S.b 0 * S.b 0)) := by rw [smul_smul]; norm_num
  Fmp_Fpp := by
    have hcd : S.c 0 * S.cdag 0 + S.cdag 0 * S.c 0 = 1 := by simpa using S.c_cdag_anticomm 0 0
    have h1 : (S.bdag 0 * S.c 0) * (S.bdag 0 * S.cdag 0) =
        (S.bdag 0 * S.bdag 0) * (S.c 0 * S.cdag 0) := by
      calc (S.bdag 0 * S.c 0) * (S.bdag 0 * S.cdag 0)
          = S.bdag 0 * (S.c 0 * S.bdag 0) * S.cdag 0 := by noncomm_ring
        _ = S.bdag 0 * (S.bdag 0 * S.c 0) * S.cdag 0 := by rw [← S.bdag_c_comm 0 0]
        _ = (S.bdag 0 * S.bdag 0) * (S.c 0 * S.cdag 0) := by noncomm_ring
    have h2 : (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.c 0) =
        (S.bdag 0 * S.bdag 0) * (S.cdag 0 * S.c 0) := by
      calc (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.c 0)
          = S.bdag 0 * (S.cdag 0 * S.bdag 0) * S.c 0 := by noncomm_ring
        _ = S.bdag 0 * (S.bdag 0 * S.cdag 0) * S.c 0 := by rw [← S.bdag_cdag_comm 0 0]
        _ = (S.bdag 0 * S.bdag 0) * (S.cdag 0 * S.c 0) := by noncomm_ring
    calc (S.bdag 0 * S.c 0) * (S.bdag 0 * S.cdag 0) + (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.c 0)
        = (S.bdag 0 * S.bdag 0) * (S.c 0 * S.cdag 0 + S.cdag 0 * S.c 0) := by rw [h1, h2, mul_add]
      _ = S.bdag 0 * S.bdag 0 := by rw [hcd, mul_one]
      _ = (2 : ℂ) • ((1 / 2 : ℂ) • (S.bdag 0 * S.bdag 0)) := by rw [smul_smul]; norm_num
  Fmm_Fmp := by
    have hcc : S.c 0 * S.c 0 = 0 := by
      have h := S.cc_anticomm 0 0; rw [← two_smul ℂ] at h
      exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) (h.trans (smul_zero (2 : ℂ)).symm)
    have h1 : (S.b 0 * S.c 0) * (S.bdag 0 * S.c 0) = (S.b 0 * S.bdag 0) * (S.c 0 * S.c 0) := by
      calc (S.b 0 * S.c 0) * (S.bdag 0 * S.c 0)
          = S.b 0 * (S.c 0 * S.bdag 0) * S.c 0 := by noncomm_ring
        _ = S.b 0 * (S.bdag 0 * S.c 0) * S.c 0 := by rw [← S.bdag_c_comm 0 0]
        _ = (S.b 0 * S.bdag 0) * (S.c 0 * S.c 0) := by noncomm_ring
    have h2 : (S.bdag 0 * S.c 0) * (S.b 0 * S.c 0) = (S.bdag 0 * S.b 0) * (S.c 0 * S.c 0) := by
      calc (S.bdag 0 * S.c 0) * (S.b 0 * S.c 0)
          = S.bdag 0 * (S.c 0 * S.b 0) * S.c 0 := by noncomm_ring
        _ = S.bdag 0 * (S.b 0 * S.c 0) * S.c 0 := by rw [← S.b_c_comm 0 0]
        _ = (S.bdag 0 * S.b 0) * (S.c 0 * S.c 0) := by noncomm_ring
    rw [h1, h2, hcc, mul_zero, mul_zero, add_zero]
  Fpp_Fpm := by
    have hdd : S.cdag 0 * S.cdag 0 = 0 := by
      have h := S.cdag_cdag_anticomm 0 0; rw [← two_smul ℂ] at h
      exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) (h.trans (smul_zero (2 : ℂ)).symm)
    have h1 : (S.bdag 0 * S.cdag 0) * (S.b 0 * S.cdag 0) =
        (S.bdag 0 * S.b 0) * (S.cdag 0 * S.cdag 0) := by
      calc (S.bdag 0 * S.cdag 0) * (S.b 0 * S.cdag 0)
          = S.bdag 0 * (S.cdag 0 * S.b 0) * S.cdag 0 := by noncomm_ring
        _ = S.bdag 0 * (S.b 0 * S.cdag 0) * S.cdag 0 := by rw [← S.b_cdag_comm 0 0]
        _ = (S.bdag 0 * S.b 0) * (S.cdag 0 * S.cdag 0) := by noncomm_ring
    have h2 : (S.b 0 * S.cdag 0) * (S.bdag 0 * S.cdag 0) =
        (S.b 0 * S.bdag 0) * (S.cdag 0 * S.cdag 0) := by
      calc (S.b 0 * S.cdag 0) * (S.bdag 0 * S.cdag 0)
          = S.b 0 * (S.cdag 0 * S.bdag 0) * S.cdag 0 := by noncomm_ring
        _ = S.b 0 * (S.bdag 0 * S.cdag 0) * S.cdag 0 := by rw [← S.bdag_cdag_comm 0 0]
        _ = (S.b 0 * S.bdag 0) * (S.cdag 0 * S.cdag 0) := by noncomm_ring
    rw [h1, h2, hdd, mul_zero, mul_zero, add_zero]
  J0_Fpp := by
    have hdd : S.cdag 0 * S.cdag 0 = 0 := by
      have h := S.cdag_cdag_anticomm 0 0; rw [← two_smul ℂ] at h
      exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) (h.trans (smul_zero (2 : ℂ)).symm)
    have hcd : S.c 0 * S.cdag 0 = 1 - S.cdag 0 * S.c 0 :=
      eq_sub_of_add_eq (by simpa using S.c_cdag_anticomm 0 0)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 1
    have h1 : (S.cdag 0 * S.c 0) * (S.bdag 0 * S.cdag 0) =
        S.bdag 0 * (S.cdag 0 * (S.c 0 * S.cdag 0)) := by
      calc (S.cdag 0 * S.c 0) * (S.bdag 0 * S.cdag 0)
          = S.cdag 0 * (S.c 0 * S.bdag 0) * S.cdag 0 := by noncomm_ring
        _ = S.cdag 0 * (S.bdag 0 * S.c 0) * S.cdag 0 := by rw [← S.bdag_c_comm 0 0]
        _ = (S.cdag 0 * S.bdag 0) * (S.c 0 * S.cdag 0) := by noncomm_ring
        _ = (S.bdag 0 * S.cdag 0) * (S.c 0 * S.cdag 0) := by rw [← S.bdag_cdag_comm 0 0]
        _ = S.bdag 0 * (S.cdag 0 * (S.c 0 * S.cdag 0)) := by noncomm_ring
    have h2 : (S.bdag 0 * S.cdag 0) * (S.cdag 0 * S.c 0) =
        S.bdag 0 * (S.cdag 0 * S.cdag 0) * S.c 0 := by noncomm_ring
    have hsub : (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) * (S.bdag 0 * S.cdag 0) -
        (S.bdag 0 * S.cdag 0) * (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) =
        (S.cdag 0 * S.c 0) * (S.bdag 0 * S.cdag 0) -
        (S.bdag 0 * S.cdag 0) * (S.cdag 0 * S.c 0) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
    rw [hsub, h1, h2, hcd, hdd]
    calc S.bdag 0 * (S.cdag 0 * (1 - S.cdag 0 * S.c 0)) - S.bdag 0 * 0 * S.c 0
        = S.bdag 0 * S.cdag 0 - S.bdag 0 * (S.cdag 0 * S.cdag 0) * S.c 0 := by noncomm_ring
      _ = S.bdag 0 * S.cdag 0 := by rw [hdd]; noncomm_ring
  J0_Fpm := by
    have hdd : S.cdag 0 * S.cdag 0 = 0 := by
      have h := S.cdag_cdag_anticomm 0 0; rw [← two_smul ℂ] at h
      exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) (h.trans (smul_zero (2 : ℂ)).symm)
    have hcd : S.c 0 * S.cdag 0 = 1 - S.cdag 0 * S.c 0 :=
      eq_sub_of_add_eq (by simpa using S.c_cdag_anticomm 0 0)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 1
    have h1 : (S.cdag 0 * S.c 0) * (S.b 0 * S.cdag 0) =
        S.b 0 * (S.cdag 0 * (S.c 0 * S.cdag 0)) := by
      calc (S.cdag 0 * S.c 0) * (S.b 0 * S.cdag 0)
          = S.cdag 0 * (S.c 0 * S.b 0) * S.cdag 0 := by noncomm_ring
        _ = S.cdag 0 * (S.b 0 * S.c 0) * S.cdag 0 := by rw [← S.b_c_comm 0 0]
        _ = (S.cdag 0 * S.b 0) * (S.c 0 * S.cdag 0) := by noncomm_ring
        _ = (S.b 0 * S.cdag 0) * (S.c 0 * S.cdag 0) := by rw [← S.b_cdag_comm 0 0]
        _ = S.b 0 * (S.cdag 0 * (S.c 0 * S.cdag 0)) := by noncomm_ring
    have h2 : (S.b 0 * S.cdag 0) * (S.cdag 0 * S.c 0) =
        S.b 0 * (S.cdag 0 * S.cdag 0) * S.c 0 := by noncomm_ring
    have hsub : (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) * (S.b 0 * S.cdag 0) -
        (S.b 0 * S.cdag 0) * (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) =
        (S.cdag 0 * S.c 0) * (S.b 0 * S.cdag 0) -
        (S.b 0 * S.cdag 0) * (S.cdag 0 * S.c 0) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
    rw [hsub, h1, h2, hcd, hdd]
    calc S.b 0 * (S.cdag 0 * (1 - S.cdag 0 * S.c 0)) - S.b 0 * 0 * S.c 0
        = S.b 0 * S.cdag 0 - S.b 0 * (S.cdag 0 * S.cdag 0) * S.c 0 := by noncomm_ring
      _ = S.b 0 * S.cdag 0 := by rw [hdd]; noncomm_ring
  J0_Fmp := by
    have hcc : S.c 0 * S.c 0 = 0 := by
      have h := S.cc_anticomm 0 0; rw [← two_smul ℂ] at h
      exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) (h.trans (smul_zero (2 : ℂ)).symm)
    have hcd : S.c 0 * S.cdag 0 = 1 - S.cdag 0 * S.c 0 :=
      eq_sub_of_add_eq (by simpa using S.c_cdag_anticomm 0 0)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, neg_div]
    have h1 : (S.cdag 0 * S.c 0) * (S.bdag 0 * S.c 0) =
        S.bdag 0 * S.cdag 0 * (S.c 0 * S.c 0) := by
      calc (S.cdag 0 * S.c 0) * (S.bdag 0 * S.c 0)
          = S.cdag 0 * (S.c 0 * S.bdag 0) * S.c 0 := by noncomm_ring
        _ = S.cdag 0 * (S.bdag 0 * S.c 0) * S.c 0 := by rw [← S.bdag_c_comm 0 0]
        _ = (S.cdag 0 * S.bdag 0) * (S.c 0 * S.c 0) := by noncomm_ring
        _ = S.bdag 0 * S.cdag 0 * (S.c 0 * S.c 0) := by rw [← S.bdag_cdag_comm 0 0]
    have h2 : (S.bdag 0 * S.c 0) * (S.cdag 0 * S.c 0) =
        S.bdag 0 * (S.c 0 * S.cdag 0) * S.c 0 := by noncomm_ring
    have hsub : (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) * (S.bdag 0 * S.c 0) -
        (S.bdag 0 * S.c 0) * (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) =
        (S.cdag 0 * S.c 0) * (S.bdag 0 * S.c 0) -
        (S.bdag 0 * S.c 0) * (S.cdag 0 * S.c 0) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
    rw [hsub, h1, h2, hcc, hcd]
    have hneg : S.bdag 0 * S.cdag 0 * 0 - S.bdag 0 * (1 - S.cdag 0 * S.c 0) * S.c 0 =
        -(S.bdag 0 * S.c 0) := by
      calc S.bdag 0 * S.cdag 0 * 0 - S.bdag 0 * (1 - S.cdag 0 * S.c 0) * S.c 0
          = -(S.bdag 0 * S.c 0 - S.bdag 0 * S.cdag 0 * (S.c 0 * S.c 0)) := by noncomm_ring
        _ = -(S.bdag 0 * S.c 0) := by rw [hcc]; noncomm_ring
    rw [hneg, smul_neg, neg_smul]
  J0_Fmm := by
    have hcc : S.c 0 * S.c 0 = 0 := by
      have h := S.cc_anticomm 0 0; rw [← two_smul ℂ] at h
      exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) (h.trans (smul_zero (2 : ℂ)).symm)
    have hcd : S.c 0 * S.cdag 0 = 1 - S.cdag 0 * S.c 0 :=
      eq_sub_of_add_eq (by simpa using S.c_cdag_anticomm 0 0)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, neg_div]
    have h1 : (S.cdag 0 * S.c 0) * (S.b 0 * S.c 0) =
        S.b 0 * S.cdag 0 * (S.c 0 * S.c 0) := by
      calc (S.cdag 0 * S.c 0) * (S.b 0 * S.c 0)
          = S.cdag 0 * (S.c 0 * S.b 0) * S.c 0 := by noncomm_ring
        _ = S.cdag 0 * (S.b 0 * S.c 0) * S.c 0 := by rw [← S.b_c_comm 0 0]
        _ = (S.cdag 0 * S.b 0) * (S.c 0 * S.c 0) := by noncomm_ring
        _ = S.b 0 * S.cdag 0 * (S.c 0 * S.c 0) := by rw [← S.b_cdag_comm 0 0]
    have h2 : (S.b 0 * S.c 0) * (S.cdag 0 * S.c 0) =
        S.b 0 * (S.c 0 * S.cdag 0) * S.c 0 := by noncomm_ring
    have hsub : (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) * (S.b 0 * S.c 0) -
        (S.b 0 * S.c 0) * (S.cdag 0 * S.c 0 - (1 / 2 : ℂ) • (1 : A)) =
        (S.cdag 0 * S.c 0) * (S.b 0 * S.c 0) -
        (S.b 0 * S.c 0) * (S.cdag 0 * S.c 0) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
    rw [hsub, h1, h2, hcc, hcd]
    have hneg : S.b 0 * S.cdag 0 * 0 - S.b 0 * (1 - S.cdag 0 * S.c 0) * S.c 0 =
        -(S.b 0 * S.c 0) := by
      calc S.b 0 * S.cdag 0 * 0 - S.b 0 * (1 - S.cdag 0 * S.c 0) * S.c 0
          = -(S.b 0 * S.c 0 - S.b 0 * S.cdag 0 * (S.c 0 * S.c 0)) := by noncomm_ring
        _ = -(S.b 0 * S.c 0) := by rw [hcc]; noncomm_ring
    rw [hneg, smul_neg, neg_smul]
  S0_Fpp := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 1
    have h1 : (S.bdag 0 * S.b 0) * (S.bdag 0 * S.cdag 0) =
        S.bdag 0 * (S.b 0 * S.bdag 0) * S.cdag 0 := by noncomm_ring
    have h2 : (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.b 0) =
        S.bdag 0 * S.bdag 0 * S.b 0 * S.cdag 0 := by
      calc (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.b 0)
          = S.bdag 0 * (S.cdag 0 * S.bdag 0) * S.b 0 := by noncomm_ring
        _ = S.bdag 0 * (S.bdag 0 * S.cdag 0) * S.b 0 := by rw [← S.bdag_cdag_comm 0 0]
        _ = S.bdag 0 * S.bdag 0 * (S.cdag 0 * S.b 0) := by noncomm_ring
        _ = S.bdag 0 * S.bdag 0 * (S.b 0 * S.cdag 0) := by rw [← S.b_cdag_comm 0 0]
        _ = S.bdag 0 * S.bdag 0 * S.b 0 * S.cdag 0 := by noncomm_ring
    have hsub : (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) * (S.bdag 0 * S.cdag 0) -
        (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) =
        (S.bdag 0 * S.b 0) * (S.bdag 0 * S.cdag 0) -
        (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.b 0) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
    rw [hsub, h1, h2, hbd]
    noncomm_ring
  S0_Fpm := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, neg_div]
    simp only [neg_smul]
    congr 1
    have h2 : (S.b 0 * S.cdag 0) * (S.bdag 0 * S.b 0) =
        (S.b 0 * S.bdag 0) * S.b 0 * S.cdag 0 := by
      calc (S.b 0 * S.cdag 0) * (S.bdag 0 * S.b 0)
          = S.b 0 * (S.cdag 0 * S.bdag 0) * S.b 0 := by noncomm_ring
        _ = S.b 0 * (S.bdag 0 * S.cdag 0) * S.b 0 := by rw [← S.bdag_cdag_comm 0 0]
        _ = S.b 0 * S.bdag 0 * (S.cdag 0 * S.b 0) := by noncomm_ring
        _ = S.b 0 * S.bdag 0 * (S.b 0 * S.cdag 0) := by rw [← S.b_cdag_comm 0 0]
        _ = (S.b 0 * S.bdag 0) * S.b 0 * S.cdag 0 := by noncomm_ring
    have hsub : (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) * (S.b 0 * S.cdag 0) -
        (S.b 0 * S.cdag 0) * (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) =
        (S.bdag 0 * S.b 0) * (S.b 0 * S.cdag 0) -
        (S.b 0 * S.cdag 0) * (S.bdag 0 * S.b 0) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
    rw [hsub, h2, hbd]
    have hneg : S.bdag 0 * S.b 0 * (S.b 0 * S.cdag 0) -
        (S.bdag 0 * S.b 0 + 1) * S.b 0 * S.cdag 0 = -(S.b 0 * S.cdag 0) := by noncomm_ring
    rw [hneg, smul_neg]
  S0_Fmp := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 1
    have h1 : (S.bdag 0 * S.b 0) * (S.bdag 0 * S.c 0) =
        S.bdag 0 * (S.b 0 * S.bdag 0) * S.c 0 := by noncomm_ring
    have h2 : (S.bdag 0 * S.c 0) * (S.bdag 0 * S.b 0) =
        S.bdag 0 * S.bdag 0 * S.b 0 * S.c 0 := by
      calc (S.bdag 0 * S.c 0) * (S.bdag 0 * S.b 0)
          = S.bdag 0 * (S.c 0 * S.bdag 0) * S.b 0 := by noncomm_ring
        _ = S.bdag 0 * (S.bdag 0 * S.c 0) * S.b 0 := by rw [← S.bdag_c_comm 0 0]
        _ = S.bdag 0 * S.bdag 0 * (S.c 0 * S.b 0) := by noncomm_ring
        _ = S.bdag 0 * S.bdag 0 * (S.b 0 * S.c 0) := by rw [← S.b_c_comm 0 0]
        _ = S.bdag 0 * S.bdag 0 * S.b 0 * S.c 0 := by noncomm_ring
    have hsub : (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) * (S.bdag 0 * S.c 0) -
        (S.bdag 0 * S.c 0) * (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) =
        (S.bdag 0 * S.b 0) * (S.bdag 0 * S.c 0) -
        (S.bdag 0 * S.c 0) * (S.bdag 0 * S.b 0) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
    rw [hsub, h1, h2, hbd]
    noncomm_ring
  S0_Fmm := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, neg_div]
    simp only [neg_smul]
    have h2 : (S.b 0 * S.c 0) * (S.bdag 0 * S.b 0) =
        (S.b 0 * S.bdag 0) * S.b 0 * S.c 0 := by
      calc (S.b 0 * S.c 0) * (S.bdag 0 * S.b 0)
          = S.b 0 * (S.c 0 * S.bdag 0) * S.b 0 := by noncomm_ring
        _ = S.b 0 * (S.bdag 0 * S.c 0) * S.b 0 := by rw [← S.bdag_c_comm 0 0]
        _ = S.b 0 * S.bdag 0 * (S.c 0 * S.b 0) := by noncomm_ring
        _ = S.b 0 * S.bdag 0 * (S.b 0 * S.c 0) := by rw [← S.b_c_comm 0 0]
        _ = (S.b 0 * S.bdag 0) * S.b 0 * S.c 0 := by noncomm_ring
    have hsub : (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) * (S.b 0 * S.c 0) -
        (S.b 0 * S.c 0) * (S.bdag 0 * S.b 0 + (1 / 2 : ℂ) • (1 : A)) =
        (S.bdag 0 * S.b 0) * (S.b 0 * S.c 0) -
        (S.b 0 * S.c 0) * (S.bdag 0 * S.b 0) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
    rw [hsub, h2, hbd]
    have hneg : S.bdag 0 * S.b 0 * (S.b 0 * S.c 0) -
        (S.bdag 0 * S.b 0 + 1) * S.b 0 * S.c 0 = -(S.b 0 * S.c 0) := by noncomm_ring
    rw [hneg, smul_neg]
  Sp_Fpm := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have h2 : (S.b 0 * S.cdag 0) * (S.bdag 0 * S.bdag 0) =
        (S.b 0 * S.bdag 0) * S.bdag 0 * S.cdag 0 := by
      calc (S.b 0 * S.cdag 0) * (S.bdag 0 * S.bdag 0)
          = S.b 0 * (S.cdag 0 * S.bdag 0) * S.bdag 0 := by noncomm_ring
        _ = S.b 0 * (S.bdag 0 * S.cdag 0) * S.bdag 0 := by rw [← S.bdag_cdag_comm 0 0]
        _ = (S.b 0 * S.bdag 0) * (S.cdag 0 * S.bdag 0) := by noncomm_ring
        _ = (S.b 0 * S.bdag 0) * (S.bdag 0 * S.cdag 0) := by rw [← S.bdag_cdag_comm 0 0]
        _ = (S.b 0 * S.bdag 0) * S.bdag 0 * S.cdag 0 := by noncomm_ring
    have hcalc : (S.bdag 0 * S.bdag 0) * (S.b 0 * S.cdag 0) -
        (S.b 0 * S.cdag 0) * (S.bdag 0 * S.bdag 0) = (-2 : ℂ) • (S.bdag 0 * S.cdag 0) := by
      rw [h2, hbd]
      calc (S.bdag 0 * S.bdag 0) * (S.b 0 * S.cdag 0) -
            (S.bdag 0 * S.b 0 + 1) * S.bdag 0 * S.cdag 0
          = S.bdag 0 * S.bdag 0 * S.b 0 * S.cdag 0 -
            S.bdag 0 * (S.b 0 * S.bdag 0) * S.cdag 0 - S.bdag 0 * S.cdag 0 := by noncomm_ring
        _ = S.bdag 0 * S.bdag 0 * S.b 0 * S.cdag 0 -
            S.bdag 0 * (S.bdag 0 * S.b 0 + 1) * S.cdag 0 - S.bdag 0 * S.cdag 0 := by rw [hbd]
        _ = -(S.bdag 0 * S.cdag 0 + S.bdag 0 * S.cdag 0) := by noncomm_ring
        _ = (-2 : ℂ) • (S.bdag 0 * S.cdag 0) := by rw [← two_smul ℂ, ← neg_smul]
    rw [hcalc, smul_smul, show (1 / 2 : ℂ) * (-2 : ℂ) = -(1 : ℂ) by norm_num, neg_smul, one_smul]
  Sp_Fmm := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have h2 : (S.b 0 * S.c 0) * (S.bdag 0 * S.bdag 0) =
        (S.b 0 * S.bdag 0) * S.bdag 0 * S.c 0 := by
      calc (S.b 0 * S.c 0) * (S.bdag 0 * S.bdag 0)
          = S.b 0 * (S.c 0 * S.bdag 0) * S.bdag 0 := by noncomm_ring
        _ = S.b 0 * (S.bdag 0 * S.c 0) * S.bdag 0 := by rw [← S.bdag_c_comm 0 0]
        _ = (S.b 0 * S.bdag 0) * (S.c 0 * S.bdag 0) := by noncomm_ring
        _ = (S.b 0 * S.bdag 0) * (S.bdag 0 * S.c 0) := by rw [← S.bdag_c_comm 0 0]
        _ = (S.b 0 * S.bdag 0) * S.bdag 0 * S.c 0 := by noncomm_ring
    have hcalc : (S.bdag 0 * S.bdag 0) * (S.b 0 * S.c 0) -
        (S.b 0 * S.c 0) * (S.bdag 0 * S.bdag 0) = (-2 : ℂ) • (S.bdag 0 * S.c 0) := by
      rw [h2, hbd]
      calc (S.bdag 0 * S.bdag 0) * (S.b 0 * S.c 0) -
            (S.bdag 0 * S.b 0 + 1) * S.bdag 0 * S.c 0
          = S.bdag 0 * S.bdag 0 * S.b 0 * S.c 0 -
            S.bdag 0 * (S.b 0 * S.bdag 0) * S.c 0 - S.bdag 0 * S.c 0 := by noncomm_ring
        _ = S.bdag 0 * S.bdag 0 * S.b 0 * S.c 0 -
            S.bdag 0 * (S.bdag 0 * S.b 0 + 1) * S.c 0 - S.bdag 0 * S.c 0 := by rw [hbd]
        _ = -(S.bdag 0 * S.c 0 + S.bdag 0 * S.c 0) := by noncomm_ring
        _ = (-2 : ℂ) • (S.bdag 0 * S.c 0) := by rw [← two_smul ℂ, ← neg_smul]
    rw [hcalc, smul_smul, show (1 / 2 : ℂ) * (-2 : ℂ) = -(1 : ℂ) by norm_num, neg_smul, one_smul]
  Sp_Fpp := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have h2 : (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.bdag 0) =
        (S.bdag 0 * S.bdag 0) * (S.bdag 0 * S.cdag 0) := by
      calc (S.bdag 0 * S.cdag 0) * (S.bdag 0 * S.bdag 0)
          = S.bdag 0 * (S.cdag 0 * S.bdag 0) * S.bdag 0 := by noncomm_ring
        _ = S.bdag 0 * (S.bdag 0 * S.cdag 0) * S.bdag 0 := by rw [← S.bdag_cdag_comm 0 0]
        _ = (S.bdag 0 * S.bdag 0) * (S.cdag 0 * S.bdag 0) := by noncomm_ring
        _ = (S.bdag 0 * S.bdag 0) * (S.bdag 0 * S.cdag 0) := by rw [← S.bdag_cdag_comm 0 0]
    rw [h2, sub_self, smul_zero]
  Sp_Fmp := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have h2 : (S.bdag 0 * S.c 0) * (S.bdag 0 * S.bdag 0) =
        (S.bdag 0 * S.bdag 0) * (S.bdag 0 * S.c 0) := by
      calc (S.bdag 0 * S.c 0) * (S.bdag 0 * S.bdag 0)
          = S.bdag 0 * (S.c 0 * S.bdag 0) * S.bdag 0 := by noncomm_ring
        _ = S.bdag 0 * (S.bdag 0 * S.c 0) * S.bdag 0 := by rw [← S.bdag_c_comm 0 0]
        _ = (S.bdag 0 * S.bdag 0) * (S.c 0 * S.bdag 0) := by noncomm_ring
        _ = (S.bdag 0 * S.bdag 0) * (S.bdag 0 * S.c 0) := by rw [← S.bdag_c_comm 0 0]
    rw [h2, sub_self, smul_zero]
  Sm_Fpp := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have h2 : (S.bdag 0 * S.cdag 0) * (S.b 0 * S.b 0) =
        S.bdag 0 * S.b 0 * S.b 0 * S.cdag 0 := by
      calc (S.bdag 0 * S.cdag 0) * (S.b 0 * S.b 0)
          = S.bdag 0 * (S.cdag 0 * S.b 0) * S.b 0 := by noncomm_ring
        _ = S.bdag 0 * (S.b 0 * S.cdag 0) * S.b 0 := by rw [← S.b_cdag_comm 0 0]
        _ = (S.bdag 0 * S.b 0) * (S.cdag 0 * S.b 0) := by noncomm_ring
        _ = (S.bdag 0 * S.b 0) * (S.b 0 * S.cdag 0) := by rw [← S.b_cdag_comm 0 0]
        _ = S.bdag 0 * S.b 0 * S.b 0 * S.cdag 0 := by noncomm_ring
    have hcalc : (S.b 0 * S.b 0) * (S.bdag 0 * S.cdag 0) -
        (S.bdag 0 * S.cdag 0) * (S.b 0 * S.b 0) = (2 : ℂ) • (S.b 0 * S.cdag 0) := by
      rw [h2]
      simp only [← mul_assoc]
      rw [mul_assoc (S.b 0) (S.b 0) (S.bdag 0), hbd]
      have hres : S.b 0 * (S.bdag 0 * S.b 0 + 1) * S.cdag 0 - S.bdag 0 * S.b 0 * S.b 0 * S.cdag 0 =
          S.b 0 * S.cdag 0 + S.b 0 * S.cdag 0 := by
        calc S.b 0 * (S.bdag 0 * S.b 0 + 1) * S.cdag 0 - S.bdag 0 * S.b 0 * S.b 0 * S.cdag 0
            = (S.b 0 * S.bdag 0) * S.b 0 * S.cdag 0 + S.b 0 * S.cdag 0 -
                S.bdag 0 * S.b 0 * S.b 0 * S.cdag 0 := by noncomm_ring
          _ = (S.bdag 0 * S.b 0 + 1) * S.b 0 * S.cdag 0 + S.b 0 * S.cdag 0 -
                S.bdag 0 * S.b 0 * S.b 0 * S.cdag 0 := by rw [hbd]
          _ = S.b 0 * S.cdag 0 + S.b 0 * S.cdag 0 := by noncomm_ring
      exact hres.trans (two_smul ℂ _).symm
    rw [hcalc, smul_smul]; norm_num
  Sm_Fmp := by
    have hbd : S.b 0 * S.bdag 0 = S.bdag 0 * S.b 0 + 1 :=
      (sub_eq_iff_eq_add.mp (by simpa using S.b_bdag_comm 0 0)).trans (add_comm _ _)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have h2 : (S.bdag 0 * S.c 0) * (S.b 0 * S.b 0) =
        S.bdag 0 * S.b 0 * S.b 0 * S.c 0 := by
      calc (S.bdag 0 * S.c 0) * (S.b 0 * S.b 0)
          = S.bdag 0 * (S.c 0 * S.b 0) * S.b 0 := by noncomm_ring
        _ = S.bdag 0 * (S.b 0 * S.c 0) * S.b 0 := by rw [← S.b_c_comm 0 0]
        _ = (S.bdag 0 * S.b 0) * (S.c 0 * S.b 0) := by noncomm_ring
        _ = (S.bdag 0 * S.b 0) * (S.b 0 * S.c 0) := by rw [← S.b_c_comm 0 0]
        _ = S.bdag 0 * S.b 0 * S.b 0 * S.c 0 := by noncomm_ring
    have hcalc : (S.b 0 * S.b 0) * (S.bdag 0 * S.c 0) -
        (S.bdag 0 * S.c 0) * (S.b 0 * S.b 0) = (2 : ℂ) • (S.b 0 * S.c 0) := by
      rw [h2]
      simp only [← mul_assoc]
      rw [mul_assoc (S.b 0) (S.b 0) (S.bdag 0), hbd]
      have hres : S.b 0 * (S.bdag 0 * S.b 0 + 1) * S.c 0 - S.bdag 0 * S.b 0 * S.b 0 * S.c 0 =
          S.b 0 * S.c 0 + S.b 0 * S.c 0 := by
        calc S.b 0 * (S.bdag 0 * S.b 0 + 1) * S.c 0 - S.bdag 0 * S.b 0 * S.b 0 * S.c 0
            = (S.b 0 * S.bdag 0) * S.b 0 * S.c 0 + S.b 0 * S.c 0 -
                S.bdag 0 * S.b 0 * S.b 0 * S.c 0 := by noncomm_ring
          _ = (S.bdag 0 * S.b 0 + 1) * S.b 0 * S.c 0 + S.b 0 * S.c 0 -
                S.bdag 0 * S.b 0 * S.b 0 * S.c 0 := by rw [hbd]
          _ = S.b 0 * S.c 0 + S.b 0 * S.c 0 := by noncomm_ring
      exact hres.trans (two_smul ℂ _).symm
    rw [hcalc, smul_smul]; norm_num
  Sm_Fpm := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have h2 : (S.b 0 * S.cdag 0) * (S.b 0 * S.b 0) =
        (S.b 0 * S.b 0) * (S.b 0 * S.cdag 0) := by
      calc (S.b 0 * S.cdag 0) * (S.b 0 * S.b 0)
          = S.b 0 * (S.cdag 0 * S.b 0) * S.b 0 := by noncomm_ring
        _ = S.b 0 * (S.b 0 * S.cdag 0) * S.b 0 := by rw [← S.b_cdag_comm 0 0]
        _ = (S.b 0 * S.b 0) * (S.cdag 0 * S.b 0) := by noncomm_ring
        _ = (S.b 0 * S.b 0) * (S.b 0 * S.cdag 0) := by rw [← S.b_cdag_comm 0 0]
    rw [h2, sub_self, smul_zero]
  Sm_Fmm := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have h2 : (S.b 0 * S.c 0) * (S.b 0 * S.b 0) =
        (S.b 0 * S.b 0) * (S.b 0 * S.c 0) := by
      calc (S.b 0 * S.c 0) * (S.b 0 * S.b 0)
          = S.b 0 * (S.c 0 * S.b 0) * S.b 0 := by noncomm_ring
        _ = S.b 0 * (S.b 0 * S.c 0) * S.b 0 := by rw [← S.b_c_comm 0 0]
        _ = (S.b 0 * S.b 0) * (S.c 0 * S.b 0) := by noncomm_ring
        _ = (S.b 0 * S.b 0) * (S.b 0 * S.c 0) := by rw [← S.b_c_comm 0 0]
    rw [h2, sub_self, smul_zero]

/-- **Countermodel Disproving Eq. (4.12) `[S₀² - J₀², F⁺₋] = 0`** on the Fock space `FockSpace 1 1`. -/
theorem eq_4_12_countermodel_fock :
    let L := (fockSuperHeisenbergSurface 1 1).toOSp22
    (L.S0 * L.S0 - L.J0 * L.J0) * L.Fpm - L.Fpm * (L.S0 * L.S0 - L.J0 * L.J0) ≠ 0 := by
  intro L h
  have hact := congrArg (fun f : Module.End ℂ (FockSpace 1 1) =>
    f ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ] (1 : CliffordAlgebra 0))) h
  -- On `X 0 ⊗ₜ 1`, `b 0 (X 0) = 1`, `c 0 (1) = 0`, `S0 (X 0 ⊗ₜ 1) = (3/4)(X 0 ⊗ₜ 1)`,
  -- `J0 (X 0 ⊗ₜ 1) = (-1/4)(X 0 ⊗ₜ 1)`, `Fpm (X 0 ⊗ₜ 1) = 1 ⊗ₜ ι 0 e₀`,
  -- `S0 (1 ⊗ₜ ι 0 e₀) = (1/4)(1 ⊗ₜ ι 0 e₀)`, `J0 (1 ⊗ₜ ι 0 e₀) = (1/4)(1 ⊗ₜ ι 0 e₀)`,
  -- so `(S0² - J0²) Fpm (X 0 ⊗ₜ 1) = (1/16 - 1/16) = 0`, while
  -- `Fpm (S0² - J0²) (X 0 ⊗ₜ 1) = (9/16 - 1/16) (1 ⊗ₜ ι 0 e₀) = (1/2)(1 ⊗ₜ ι 0 e₀) ≠ 0`!
  have h_eval : ((((L.S0 * L.S0 - L.J0 * L.J0) * L.Fpm -
      L.Fpm * (L.S0 * L.S0 - L.J0 * L.J0))
      ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ] (1 : CliffordAlgebra 0)))) =
      (-1 / 2 : ℂ) • ((1 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ]
        CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ))) := by
    have hX : MvPolynomial.pderiv (R := ℂ) (0 : Fin 1) (MvPolynomial.X 0) = 1 :=
      MvPolynomial.pderiv_X_self 0
    have h1p : MvPolynomial.pderiv (R := ℂ) (0 : Fin 1) (1 : MvPolynomial (Fin 1) ℂ) = 0 := by
      simp
    have hc1 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 1 → ℂ)))
        (LinearMap.proj 0) (1 : CliffordAlgebra 0) = 0 := by simp
    let vX : FockSpace 1 1 := (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ] (1 : CliffordAlgebra 0)
    let ve : FockSpace 1 1 := (1 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ]
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ))
    have hFpmX : L.Fpm vX = ve := by
      simp [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockB, fockCdag,
        mul_apply_eq_comp, vX, ve, hX]
    have hS0X : L.S0 vX = (3 / 4 : ℂ) • vX := by
      simp only [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockB, fockBdag,
        LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self,
        LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, MvPolynomial.pderiv_X_self,
        Derivation.coeFn_coe, mul_one, vX, hX]
      rw [smul_add, smul_smul]
      nth_rw 1 [← one_smul ℂ (MvPolynomial.X (0 : Fin 1) ⊗ₜ[ℂ] (1 : CliffordAlgebra 0))]
      rw [smul_smul, ← add_smul]
      congr 1
      norm_num
    have hJ0X : L.J0 vX = (-1 / 4 : ℂ) • vX := by
      simp [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockC, fockCdag,
        mul_apply_eq_comp, hc1, vX, smul_smul]
      rw [← neg_smul]
      congr 1
      norm_num
    have hS0e : L.S0 ve = (1 / 4 : ℂ) • ve := by
      simp [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockB, fockBdag,
        mul_apply_eq_comp, h1p, ve, smul_smul]
      norm_num
    have hJ0e : L.J0 ve = (1 / 4 : ℂ) • ve := by
      have hce : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 1 → ℂ)))
          (LinearMap.proj 0) (CliffordAlgebra.ι 0 (Pi.single 0 (1 : ℂ))) = 1 := by simp
      simp only [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockC, fockCdag,
        LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self,
        LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, hce, mul_one, ve]
      rw [smul_sub, smul_smul]
      nth_rw 1 [← one_smul ℂ ((1 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ]
        CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ)))]
      rw [smul_smul, ← sub_smul]
      congr 1
      norm_num
    change ((L.S0 * L.S0 - L.J0 * L.J0) (L.Fpm vX)) - L.Fpm ((L.S0 * L.S0 - L.J0 * L.J0) vX) =
      (-1 / 2 : ℂ) • ve
    rw [hFpmX]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.comp_apply,
      hS0e, hJ0e, hS0X, hJ0X, map_smul, smul_smul]
    rw [sub_self, zero_sub, ← sub_smul, map_smul, hFpmX]
    have hnum : (3 / 4 * (3 / 4) - -1 / 4 * (-1 / 4) : ℂ) = 1 / 2 := by norm_num
    rw [hnum, ← neg_smul (1 / 2 : ℂ) ve]
    congr 1
    norm_num
  rw [h_eval] at hact
  simp only [LinearMap.zero_apply] at hact
  have hkill := congrArg (fun v => fockCounit 1 1 (fockC (M := 1) (N := 1) 0 v)) hact
  simp only [map_smul, map_zero, fockC, LinearMap.lTensor_tmul, CliffordAlgebra.contractLeft_ι,
    LinearMap.proj_apply, Pi.single_eq_same, map_one, fockCounit_one_one, smul_eq_mul,
    mul_one] at hkill
  norm_num at hkill

set_option maxHeartbeats 400000 in
/-- **Countermodel Disproving Literal Eq. (8.17) `[S₀, C₂_PDF] = 0`** on `FockSpace 1 1`. -/
theorem eq_8_17_countermodel_fock :
    let L := (fockSuperHeisenbergSurface 1 1).toOSp22
    L.S0 * L.C2_PDF - L.C2_PDF * L.S0 ≠ 0 := by
  intro L h
  have hact := congrArg (fun f : Module.End ℂ (FockSpace 1 1) =>
    f ((1 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ]
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ)))) h
  have h1p : MvPolynomial.pderiv (R := ℂ) (0 : Fin 1) (1 : MvPolynomial (Fin 1) ℂ) = 0 := by
    simp
  have hXp : MvPolynomial.pderiv (R := ℂ) (0 : Fin 1) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) = 1 :=
    MvPolynomial.pderiv_X_self 0
  have hX2p : MvPolynomial.pderiv (R := ℂ) (0 : Fin 1)
      (MvPolynomial.X 0 * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) =
      (2 : ℂ) • MvPolynomial.X 0 := by
    rw [Derivation.leibniz, hXp, smul_eq_mul, mul_one, ← two_smul ℂ]
  have hce : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 1 → ℂ)))
      (LinearMap.proj 0) (CliffordAlgebra.ι 0 (Pi.single 0 (1 : ℂ))) = 1 := by simp
  have hc1 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 1 → ℂ)))
      (LinearMap.proj 0) (1 : CliffordAlgebra 0) = 0 := by simp
  have hee : CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ)) *
      CliffordAlgebra.ι 0 (Pi.single 0 (1 : ℂ)) = 0 := by
    simpa using CliffordAlgebra.ι_sq_scalar (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ))
  have h_eval : (L.S0 * L.C2_PDF - L.C2_PDF * L.S0)
      ((1 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ]
        CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ))) =
      (-2 : ℂ) • ((MvPolynomial.X 0 * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ]
        CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ))) := by
    let ve : FockSpace 1 1 := (1 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ]
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ))
    let vX2e : FockSpace 1 1 := (MvPolynomial.X 0 * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ]
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ))
    have hS0e : L.S0 ve = (1 / 4 : ℂ) • ve := by
      simp [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockB, fockBdag,
        mul_apply_eq_comp, h1p, ve, smul_smul]; norm_num
    have hJ0e : L.J0 ve = (1 / 4 : ℂ) • ve := by
      simp only [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockC, fockCdag,
        LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self,
        LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, hce, mul_one, ve]
      rw [smul_sub, smul_smul, ← sub_smul]
      congr 1; norm_num
    have hSme : L.Sm ve = 0 := by
      simp [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockB,
        mul_apply_eq_comp, h1p, ve]
    have hFpme : L.Fpm ve = 0 := by
      simp [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockB, fockCdag,
        mul_apply_eq_comp, h1p, ve]
    have hFmpe : L.Fmp ve = (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ] (1 : CliffordAlgebra 0) := by
      simp [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockBdag, fockC,
        mul_apply_eq_comp, hce, ve]
    have hFppX : L.Fpp ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ] (1 : CliffordAlgebra 0)) =
        vX2e := by
      simp [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockBdag, fockCdag,
        mul_apply_eq_comp, mul_comm, vX2e]
    have hS0X2e : L.S0 vX2e = (5 / 4 : ℂ) • vX2e := by
      simp only [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockB, fockBdag,
        LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self,
        LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, Derivation.coeFn_coe, hX2p, vX2e]
      rw [mul_smul_comm]
      simp only [TensorProduct.smul_tmul', smul_add, smul_smul]
      rw [show (1 / 2 : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul,
        show (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 by norm_num]
      rw [← TensorProduct.add_tmul]
      nth_rw 1 [← one_smul ℂ (MvPolynomial.X (0 : Fin 1) * MvPolynomial.X 0)]
      rw [← add_smul]
      congr 2; norm_num
    have hC2e : L.C2_PDF ve = (-2 : ℂ) • vX2e := by
      unfold OSp22LieData.C2_PDF
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self, mul_apply_eq_comp, LinearMap.comp_apply,
        hS0e, hJ0e, hSme, hFpme, hFmpe, hFppX,
        map_add, map_smul, map_zero, smul_zero, zero_add, add_zero, zero_sub]
      rw [sub_self, zero_sub, show (-2 : ℂ) = -(2 : ℂ) by norm_num]
      exact (neg_smul (2 : ℂ) vX2e).symm
    have h1 : L.S0 (L.C2_PDF ve) = (-5 / 2 : ℂ) • vX2e := by
      have ha := congrArg L.S0 hC2e
      rw [map_smul, hS0X2e, smul_smul] at ha
      rw [ha]; congr 1; norm_num
    have h2 : L.C2_PDF (L.S0 ve) = (-1 / 2 : ℂ) • vX2e := by
      have hb := congrArg L.C2_PDF hS0e
      rw [map_smul, hC2e, smul_smul] at hb
      rw [hb]; congr 1; norm_num
    have hsub : (L.S0 * L.C2_PDF - L.C2_PDF * L.S0) ve =
        L.S0 (L.C2_PDF ve) - L.C2_PDF (L.S0 ve) := by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.comp_apply]
    rw [hsub, h1, h2, ← sub_smul (-5 / 2 : ℂ) (-1 / 2 : ℂ) vX2e]
    dsimp only [vX2e]
    rw [show (-5 / 2 : ℂ) - (-1 / 2 : ℂ) = (-2 : ℂ) by norm_num]
  simp only [LinearMap.zero_apply] at hact
  have hzero : (-2 : ℂ) • ((MvPolynomial.X 0 * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ]
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 1 → ℂ)) (Pi.single 0 (1 : ℂ))) = 0 :=
    h_eval.symm.trans hact
  have hkill := congrArg (fun v => fockCounit 1 1
    (fockB 0 (fockB 0 (fockC (M := 1) (N := 1) 0 v)))) hzero
  simp only [map_neg, map_smul, map_zero, fockC, fockB, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, CliffordAlgebra.contractLeft_ι, LinearMap.proj_apply,
    Pi.single_eq_same, map_one, Derivation.coeFn_coe, hX2p, hXp, hce, smul_eq_mul,
    mul_one] at hkill
  rw [two_smul ℂ, TensorProduct.add_tmul, map_add, fockCounit_one_one] at hkill
  norm_num at hkill

/-- **Countermodel Disproving Literal Eq. (8.23)** on `FockSpace 1 1`:
literal `J_0^{Vir} = J₀`, `G⁺_{+1/2} = F⁺₊` fails `[J_0^{Vir}, G⁺_{+1/2}] = +G⁺_{+1/2}`. -/
theorem eq_8_23_literal_countermodel_fock :
    let L := (fockSuperHeisenbergSurface 1 1).toOSp22
    L.J0 * L.Fpp - L.Fpp * L.J0 ≠ L.Fpp := by
  intro L h
  rw [L.J0_Fpp] at h
  have hact := congrArg (fun f : Module.End ℂ (FockSpace 1 1) =>
    f ((1 : MvPolynomial (Fin 1) ℂ) ⊗ₜ[ℂ] (1 : CliffordAlgebra 0))) h
  have hkill := congrArg (fun v => fockCounit 1 1 (fockB 0 (fockC (M := 1) (N := 1) 0 v))) hact
  have hXp : MvPolynomial.pderiv (R := ℂ) (0 : Fin 1) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) = 1 :=
    MvPolynomial.pderiv_X_self 0
  have hce : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 1 → ℂ)))
      (LinearMap.proj 0) (CliffordAlgebra.ι 0 (Pi.single 0 (1 : ℂ))) = 1 := by simp
  simp only [L, SuperHeisenbergSurface.toOSp22, fockSuperHeisenbergSurface, fockB, fockBdag,
    fockC, fockCdag, LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    mul_one, hce, hXp, map_smul, smul_eq_mul] at hkill
  rw [fockCounit_one_one] at hkill
  norm_num at hkill

/-! ### Explicit `OSpMat 1 1 ℂ` Supermatrix Realization of `osp(2|2)` -/

noncomputable def ospMatJ0 : OSpMat 1 1 ℂ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
      ((-1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) 0 0 0
noncomputable def ospMatS0 : OSpMat 1 1 ℂ :=
  Matrix.fromBlocks 0 0 0
    (Matrix.fromBlocks ((-1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
def ospMatSp : OSpMat 1 1 ℂ :=
  Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) 0)
def ospMatSm : OSpMat 1 1 ℂ :=
  Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 0 (-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0)

def ospMatFpp : OSpMat 1 1 ℂ :=
  Matrix.fromBlocks 0 (Matrix.fromBlocks (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 0)
    (Matrix.fromBlocks 0 0 0 (-Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))) 0
def ospMatFpm : OSpMat 1 1 ℂ :=
  Matrix.fromBlocks 0 (Matrix.fromBlocks 0 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0)
    (Matrix.fromBlocks 0 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0) 0
def ospMatFmp : OSpMat 1 1 ℂ :=
  Matrix.fromBlocks 0 (Matrix.fromBlocks 0 0 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0)
    (Matrix.fromBlocks 0 0 (-Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0) 0
def ospMatFmm : OSpMat 1 1 ℂ :=
  Matrix.fromBlocks 0 (Matrix.fromBlocks 0 0 0 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
    (Matrix.fromBlocks (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 0) 0

theorem ospMat_generators_parity :
    IsOSpEven ospMatJ0 ∧ IsOSpEven ospMatS0 ∧ IsOSpEven ospMatSp ∧ IsOSpEven ospMatSm ∧
    IsOSpOdd ospMatFpp ∧ IsOSpOdd ospMatFpm ∧ IsOSpOdd ospMatFmp ∧ IsOSpOdd ospMatFmm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩ <;>
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [ospMatJ0, ospSymForm, ospSympForm, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.mul_apply, Fintype.sum_sum_type] <;> norm_num
  · refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩ <;>
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [ospMatS0, ospSymForm, ospSympForm, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.mul_apply, Fintype.sum_sum_type] <;> norm_num
  · refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩ <;>
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [ospMatSp, ospSymForm, ospSympForm, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.mul_apply, Fintype.sum_sum_type]
  · refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩ <;>
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [ospMatSm, ospSymForm, ospSympForm, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.mul_apply, Fintype.sum_sum_type]
  · refine ⟨⟨by ext i j; simp [ospMatFpp, Matrix.fromBlocks_apply₁₁],
        by ext i j; simp [ospMatFpp, Matrix.fromBlocks_apply₂₂]⟩, ?_, ?_⟩ <;>
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [ospMatFpp, ospSymForm, ospSympForm, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.mul_apply, Fintype.sum_sum_type]
  · refine ⟨⟨by ext i j; simp [ospMatFpm, Matrix.fromBlocks_apply₁₁],
        by ext i j; simp [ospMatFpm, Matrix.fromBlocks_apply₂₂]⟩, ?_, ?_⟩ <;>
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [ospMatFpm, ospSymForm, ospSympForm, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.mul_apply, Fintype.sum_sum_type]
  · refine ⟨⟨by ext i j; simp [ospMatFmp, Matrix.fromBlocks_apply₁₁],
        by ext i j; simp [ospMatFmp, Matrix.fromBlocks_apply₂₂]⟩, ?_, ?_⟩ <;>
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [ospMatFmp, ospSymForm, ospSympForm, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.mul_apply, Fintype.sum_sum_type]
  · refine ⟨⟨by ext i j; simp [ospMatFmm, Matrix.fromBlocks_apply₁₁],
        by ext i j; simp [ospMatFmm, Matrix.fromBlocks_apply₂₂]⟩, ?_, ?_⟩ <;>
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [ospMatFmm, ospSymForm, ospSympForm, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.mul_apply, Fintype.sum_sum_type]

set_option maxHeartbeats 400000 in
/-- Explicit `OSpMat 1 1 ℂ` realization matching `superBracket` to `OSp22LieData`. -/
noncomputable def ospMatToOSp22 : OSp22LieData (OSpMat 1 1 ℂ) where
  J0 := ospMatJ0
  S0 := ospMatS0
  Sp := ospMatSp
  Sm := ospMatSm
  Fpp := ospMatFpp
  Fpm := ospMatFpm
  Fmp := ospMatFmp
  Fmm := ospMatFmm
  S0_Sp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatS0, ospMatSp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type] <;> norm_num
  S0_Sm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatS0, ospMatSm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type] <;> norm_num
  Sp_Sm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatS0, ospMatSp, ospMatSm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type] <;> norm_num
  J0_S0 := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatJ0, ospMatS0, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  J0_Sp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatJ0, ospMatSp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  J0_Sm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatJ0, ospMatSm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Fpp_sq := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatFpp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Fpm_sq := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatFpm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Fmp_sq := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatFmp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Fmm_sq := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatFmm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Fmm_Fpp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatFmm, ospMatFpp, ospMatS0, ospMatJ0, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.mul_apply, Fintype.sum_sum_type, Complex.I_sq] <;> norm_num
  Fpm_Fmp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatFpm, ospMatFmp, ospMatS0, ospMatJ0, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.mul_apply, Fintype.sum_sum_type, Complex.I_sq] <;> norm_num
  Fmm_Fpm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatFmm, ospMatFpm, ospMatSm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Complex.I_sq] <;> norm_num
  Fmp_Fpp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatFmp, ospMatFpp, ospMatSp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Complex.I_sq] <;> norm_num
  Fmm_Fmp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatFmm, ospMatFmp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Fpp_Fpm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatFpp, ospMatFpm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  J0_Fpp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatJ0, ospMatFpp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type] <;> ring
  J0_Fpm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatJ0, ospMatFpm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type] <;> ring
  J0_Fmp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [ospMatJ0, ospMatFmp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.zero_eta, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, neg_zero, sub_zero, zero_sub] <;> ring
  J0_Fmm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [ospMatJ0, ospMatFmm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, mul_zero, zero_mul,
      add_zero, zero_add, neg_zero, sub_zero, zero_sub] <;>
    simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;>
    norm_num
  S0_Fpp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatS0, ospMatFpp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type] <;> ring
  S0_Fpm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatS0, ospMatFpm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type] <;> ring
  S0_Fmp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatS0, ospMatFmp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type] <;> ring
  S0_Fmm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatS0, ospMatFmm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type] <;> ring
  Sp_Fpm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatSp, ospMatFpm, ospMatFpp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Sp_Fmm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatSp, ospMatFmm, ospMatFmp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Sp_Fpp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatSp, ospMatFpp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Sp_Fmp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatSp, ospMatFmp, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Sm_Fpp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatSm, ospMatFpp, ospMatFpm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Sm_Fmp := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatSm, ospMatFmp, ospMatFmm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Sm_Fpm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatSm, ospMatFpm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
  Sm_Fmm := by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ospMatSm, ospMatFmm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

theorem ospMat_noncomm_witness : ospMatS0 * ospMatSp ≠ ospMatSp * ospMatS0 := by
  intro h
  have h1 := ospMatToOSp22.S0_Sp
  change ospMatS0 * ospMatSp - ospMatSp * ospMatS0 = ospMatSp at h1
  rw [h, sub_self] at h1
  have h21 := congrArg (fun M : OSpMat 1 1 ℂ => M (.inr (.inr 0)) (.inr (.inl 0))) h1
  simp [ospMatSp, Matrix.fromBlocks_apply₂₂] at h21

end OSp22Realizations

/-- T17 non-vacuous `Inhabited` instance for `OSp22LieData` outside `section` `variable` blocks
(typeclass binders only). -/
noncomputable instance : Inhabited (OSp22LieData (OSpMat 1 1 ℂ)) := ⟨ospMatToOSp22⟩

/-! ## Section 4: Bogoliubov `N=2` SUSY QM & Multi-Mode `osp(2N|2M)` Families (Sec 4.1.2, 4.2, App B.2) -/

section BogoliubovAndMultiModeSUSY

variable {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- Multi-mode Bogoliubov bosonic operator `B_i = ∑_α (X_{iα} b_α + Y_{αi} b†_α)` (Eq. 4.30). -/
def bogoliubovB (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) (i : Fin N) : A :=
  ∑ α, (X i α • S.b α + Y α i • S.bdag α)

/-- Adjoint multi-mode Bogoliubov operator `B†_i = ∑_α (X*_{iα} b†_α + Y*_{αi} b_α)`. -/
def bogoliubovBdag (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) (i : Fin N) : A :=
  ∑ α, (star (X i α) • S.bdag α + star (Y α i) • S.b α)

/-- Corrected multi-mode bosonic commutator matrix `Z = X X† - Yᵀ Ȳ` (Eq. 4.31 / B.2). -/
def bogoliubovZ (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  X * Xᴴ - Yᵀ * Y.map star

theorem bogoliubovB_comm_Bdag (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) (i j : Fin N) :
    bogoliubovB S X Y i * bogoliubovBdag S X Y j -
      bogoliubovBdag S X Y j * bogoliubovB S X Y i =
    (bogoliubovZ X Y i j) • (1 : A) := by
  unfold bogoliubovB bogoliubovBdag bogoliubovZ
  rw [Finset.sum_mul, Finset.mul_sum]
  have hinner : ∀ α, (X i α • S.b α + Y α i • S.bdag α) *
        (∑ β, (star (X j β) • S.bdag β + star (Y β j) • S.b β)) -
      (∑ β, (star (X j β) • S.bdag β + star (Y β j) • S.b β)) *
        (X i α • S.b α + Y α i • S.bdag α) =
      ∑ β, ((X i α * star (X j β) - Y α i * star (Y β j)) •
        (if α = β then (1 : A) else 0)) := by
    intro α
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hbb := S.bb_comm α β
    have hdd := S.bdag_bdag_comm α β
    have hbd := S.b_bdag_comm α β
    have hdb : S.bdag α * S.b β - S.b β * S.bdag α = -(if β = α then (1 : A) else 0) := by
      rw [← neg_sub, S.b_bdag_comm β α]
    have hcomm_op : (X i α • S.b α + Y α i • S.bdag α) *
          (star (X j β) • S.bdag β + star (Y β j) • S.b β) -
        (star (X j β) • S.bdag β + star (Y β j) • S.b β) *
          (X i α • S.b α + Y α i • S.bdag α) =
        (X i α * star (X j β)) • (S.b α * S.bdag β - S.bdag β * S.b α) +
        (X i α * star (Y β j)) • (S.b α * S.b β - S.b β * S.b α) +
        (Y α i * star (X j β)) • (S.bdag α * S.bdag β - S.bdag β * S.bdag α) +
        (Y α i * star (Y β j)) • (S.bdag α * S.b β - S.b β * S.bdag α) := by
      simp only [add_mul, mul_add, smul_mul_smul_comm, smul_sub,
        mul_comm (star (X j β)) (X i α), mul_comm (star (Y β j)) (X i α),
        mul_comm (star (X j β)) (Y α i), mul_comm (star (Y β j)) (Y α i)]
      abel
    rw [hcomm_op, hbd, hbb, hdd, hdb, smul_zero, smul_zero, add_zero, add_zero]
    by_cases hab : α = β
    · subst hab
      simp only [↓reduceIte, smul_neg, sub_smul]
      abel
    · simp [hab, Ne.symm hab]
  rw [← Finset.sum_sub_distrib]
  simp_rw [hinner]
  have hsum : (∑ α, ∑ β, (X i α * star (X j β) - Y α i * star (Y β j)) •
        (if α = β then (1 : A) else 0)) =
      (∑ α, (X i α * star (X j α) - Y α i * star (Y α j))) • (1 : A) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
  rw [hsum]
  congr 1
  simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.map_apply, Finset.sum_sub_distrib]

theorem bogoliubovB_comm_B (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) (i j : Fin N) :
    bogoliubovB S X Y i * bogoliubovB S X Y j -
      bogoliubovB S X Y j * bogoliubovB S X Y i =
    ((X * Y) i j - (X * Y) j i) • (1 : A) := by
  unfold bogoliubovB
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hinner : ∀ α, (X i α • S.b α + Y α i • S.bdag α) *
        (∑ β, (X j β • S.b β + Y β j • S.bdag β)) -
      (∑ β, (X j β • S.b β + Y β j • S.bdag β)) *
        (X i α • S.b α + Y α i • S.bdag α) =
      ∑ β, ((X i α * Y β j - X j β * Y α i) • (if α = β then (1 : A) else 0)) := by
    intro α
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hdb : S.bdag α * S.b β - S.b β * S.bdag α = -(if β = α then (1 : A) else 0) := by
      rw [← neg_sub, S.b_bdag_comm β α]
    have hcomm_op : (X i α • S.b α + Y α i • S.bdag α) * (X j β • S.b β + Y β j • S.bdag β) -
        (X j β • S.b β + Y β j • S.bdag β) * (X i α • S.b α + Y α i • S.bdag α) =
        (X i α * X j β) • (S.b α * S.b β - S.b β * S.b α) +
        (X i α * Y β j) • (S.b α * S.bdag β - S.bdag β * S.b α) +
        (Y α i * X j β) • (S.bdag α * S.b β - S.b β * S.bdag α) +
        (Y α i * Y β j) • (S.bdag α * S.bdag β - S.bdag β * S.bdag α) := by
      simp only [add_mul, mul_add, smul_mul_smul_comm, smul_sub,
        mul_comm (X j β) (X i α), mul_comm (Y β j) (X i α),
        mul_comm (X j β) (Y α i), mul_comm (Y β j) (Y α i)]
      abel
    rw [hcomm_op, S.bb_comm α β, S.b_bdag_comm α β, hdb, S.bdag_bdag_comm α β,
      smul_zero, smul_zero, zero_add, add_zero]
    by_cases hab : α = β
    · subst hab
      simp only [↓reduceIte, smul_neg, sub_smul]
      rw [mul_comm (Y α i) (X j α)]
      abel
    · simp [hab, Ne.symm hab]
  simp_rw [hinner]
  have hsum : (∑ α, ∑ β, (X i α * Y β j - X j β * Y α i) • (if α = β then (1 : A) else 0)) =
      (∑ α, (X i α * Y α j - X j α * Y α i)) • (1 : A) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun α _ => by simp
  rw [hsum]
  congr 1
  simp [Matrix.mul_apply, Finset.sum_sub_distrib]

theorem bogoliubovB_c_comm (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) (i k : Fin N) :
    bogoliubovB S X Y i * S.c k = S.c k * bogoliubovB S X Y i := by
  unfold bogoliubovB
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, S.b_c_comm, S.bdag_c_comm]

theorem bogoliubovB_cdag_comm (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) (i k : Fin N) :
    bogoliubovB S X Y i * S.cdag k = S.cdag k * bogoliubovB S X Y i := by
  unfold bogoliubovB
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, S.b_cdag_comm, S.bdag_cdag_comm]

theorem bogoliubovBdag_cdag_comm (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) (i k : Fin N) :
    bogoliubovBdag S X Y i * S.cdag k = S.cdag k * bogoliubovBdag S X Y i := by
  unfold bogoliubovBdag
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, S.bdag_cdag_comm, S.b_cdag_comm]

/-- Multi-mode `N=2` SUSY supercharge `Q = ∑_i c†_i B_i` and adjoint `Q† = ∑_i c_i B†_i` (Eq. 4.30). -/
def susyMultiQ (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) : A :=
  ∑ i, S.cdag i * bogoliubovB S X Y i

def susyMultiQdag (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) : A :=
  ∑ i, S.c i * bogoliubovBdag S X Y i

def susyMultiHbose (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) : A :=
  ∑ i, bogoliubovBdag S X Y i * bogoliubovB S X Y i

def susyMultiHfermi (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ) : A :=
  ∑ i, ∑ j, bogoliubovZ X Y i j • (S.cdag i * S.c j)

/-- `Q² = 0` holds whenever `X * Y` is symmetric (`(X * Y)ᵀ = X * Y`) (Eq. 4.36). -/
theorem susyMultiQ_sq_eq_zero (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ)
    (hXY : (X * Y)ᵀ = X * Y) :
    susyMultiQ S X Y * susyMultiQ S X Y = 0 := by
  have hBcomm : ∀ i j, bogoliubovB S X Y i * bogoliubovB S X Y j =
      bogoliubovB S X Y j * bogoliubovB S X Y i := by
    intro i j
    have hsym : (X * Y) i j = (X * Y) j i := by
      have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M j i) hXY
      simpa using h
    have h := bogoliubovB_comm_B S X Y i j
    rw [hsym, sub_self, zero_smul] at h
    exact sub_eq_zero.mp h
  unfold susyMultiQ
  rw [Finset.sum_mul]
  have hterm : ∀ i j, (S.cdag i * bogoliubovB S X Y i) * (S.cdag j * bogoliubovB S X Y j) =
      -((S.cdag j * bogoliubovB S X Y j) * (S.cdag i * bogoliubovB S X Y i)) := by
    intro i j
    have hanti : S.cdag i * S.cdag j = -(S.cdag j * S.cdag i) :=
      eq_neg_of_add_eq_zero_left (S.cdag_cdag_anticomm i j)
    calc (S.cdag i * bogoliubovB S X Y i) * (S.cdag j * bogoliubovB S X Y j)
        = S.cdag i * (bogoliubovB S X Y i * S.cdag j) * bogoliubovB S X Y j := by noncomm_ring
      _ = S.cdag i * (S.cdag j * bogoliubovB S X Y i) * bogoliubovB S X Y j := by
            rw [bogoliubovB_cdag_comm]
      _ = (S.cdag i * S.cdag j) * (bogoliubovB S X Y i * bogoliubovB S X Y j) := by noncomm_ring
      _ = (-(S.cdag j * S.cdag i)) * (bogoliubovB S X Y j * bogoliubovB S X Y i) := by
            rw [hanti, hBcomm i j]
      _ = -(S.cdag j * (S.cdag i * bogoliubovB S X Y j) * bogoliubovB S X Y i) := by noncomm_ring
      _ = -(S.cdag j * (bogoliubovB S X Y j * S.cdag i) * bogoliubovB S X Y i) := by
            rw [bogoliubovB_cdag_comm]
      _ = -((S.cdag j * bogoliubovB S X Y j) * (S.cdag i * bogoliubovB S X Y i)) := by
            noncomm_ring
  have hsum : (∑ i, ∑ j, (S.cdag i * bogoliubovB S X Y i) * (S.cdag j * bogoliubovB S X Y j)) =
      -(∑ i, ∑ j, (S.cdag i * bogoliubovB S X Y i) * (S.cdag j * bogoliubovB S X Y j)) := by
    calc (∑ i, ∑ j, (S.cdag i * bogoliubovB S X Y i) * (S.cdag j * bogoliubovB S X Y j))
        = ∑ i, ∑ j, -((S.cdag j * bogoliubovB S X Y j) * (S.cdag i * bogoliubovB S X Y i)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      _ = -∑ j, ∑ i, (S.cdag j * bogoliubovB S X Y j) * (S.cdag i * bogoliubovB S X Y i) := by
            simp_rw [Finset.sum_neg_distrib]
            rw [Finset.sum_comm]
  have h2 : (2 : ℂ) • ((∑ i, S.cdag i * bogoliubovB S X Y i) *
      (∑ j, S.cdag j * bogoliubovB S X Y j)) = 0 := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [two_smul, eq_neg_iff_add_eq_zero.mp hsum]
  have h3 : (2 : ℂ) • (susyMultiQ S X Y * susyMultiQ S X Y) = (2 : ℂ) • (0 : A) := by
    rw [smul_zero]; exact h2
  unfold susyMultiQ at h3
  rw [Finset.sum_mul] at h3
  exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) h3

/-- Exact `N=2` SUSY Hamiltonian decomposition `{Q, Q†} = H_bose + H_fermi` and Bose–Fermi
commutator cancellation `[H_bose, Q] = -c† Z B`, `[H_fermi, Q] = +c† Z B`, hence `[H_susy, Q] = 0`
(Eq. 4.21–4.28, 4.37–4.42). -/
theorem susyMulti_anticomm_and_cancellation (S : SuperHeisenbergSurface M N A)
    (X : Matrix (Fin N) (Fin M) ℂ) (Y : Matrix (Fin M) (Fin N) ℂ)
    (hXY : (X * Y)ᵀ = X * Y) :
    (susyMultiQ S X Y * susyMultiQdag S X Y + susyMultiQdag S X Y * susyMultiQ S X Y =
      susyMultiHbose S X Y + susyMultiHfermi S X Y) ∧
    (susyMultiHbose S X Y * susyMultiQ S X Y - susyMultiQ S X Y * susyMultiHbose S X Y =
      -(∑ i, ∑ j, bogoliubovZ X Y i j • (S.cdag i * bogoliubovB S X Y j))) ∧
    (susyMultiHfermi S X Y * susyMultiQ S X Y - susyMultiQ S X Y * susyMultiHfermi S X Y =
      ∑ i, ∑ j, bogoliubovZ X Y i j • (S.cdag i * bogoliubovB S X Y j)) ∧
    ((susyMultiHbose S X Y + susyMultiHfermi S X Y) * susyMultiQ S X Y -
      susyMultiQ S X Y * (susyMultiHbose S X Y + susyMultiHfermi S X Y) = 0) := by
  have hBB : ∀ j i, bogoliubovB S X Y j * bogoliubovB S X Y i =
      bogoliubovB S X Y i * bogoliubovB S X Y j := by
    intro j i
    have hsym : (X * Y) j i = (X * Y) i j := by
      have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) hXY
      simpa using h
    have h := bogoliubovB_comm_B S X Y j i
    rw [hsym, sub_self, zero_smul] at h
    exact sub_eq_zero.mp h
  have hBcomm : ∀ i j, bogoliubovB S X Y i * bogoliubovBdag S X Y j =
      bogoliubovBdag S X Y j * bogoliubovB S X Y i + bogoliubovZ X Y i j • (1 : A) :=
    fun i j => (sub_eq_iff_eq_add.mp (bogoliubovB_comm_Bdag S X Y i j)).trans (add_comm _ _)
  have h1 : susyMultiQ S X Y * susyMultiQdag S X Y + susyMultiQdag S X Y * susyMultiQ S X Y =
      susyMultiHbose S X Y + susyMultiHfermi S X Y := by
    have hterm : ∀ i j,
        (S.cdag i * bogoliubovB S X Y i) * (S.c j * bogoliubovBdag S X Y j) +
        (S.c j * bogoliubovBdag S X Y j) * (S.cdag i * bogoliubovB S X Y i) =
        (if i = j then bogoliubovBdag S X Y j * bogoliubovB S X Y i else 0) +
        bogoliubovZ X Y i j • (S.cdag i * S.c j) := by
      intro i j
      have hcanti : S.c j * S.cdag i = (if j = i then (1 : A) else 0) - S.cdag i * S.c j :=
        eq_sub_of_add_eq (S.c_cdag_anticomm j i)
      calc (S.cdag i * bogoliubovB S X Y i) * (S.c j * bogoliubovBdag S X Y j) +
            (S.c j * bogoliubovBdag S X Y j) * (S.cdag i * bogoliubovB S X Y i)
          = (S.cdag i * S.c j) * (bogoliubovB S X Y i * bogoliubovBdag S X Y j) +
            (S.c j * S.cdag i) * (bogoliubovBdag S X Y j * bogoliubovB S X Y i) := by
              rw [← mul_assoc (S.cdag i * bogoliubovB S X Y i) (S.c j) (bogoliubovBdag S X Y j),
                mul_assoc (S.cdag i) (bogoliubovB S X Y i) (S.c j),
                bogoliubovB_c_comm,
                ← mul_assoc (S.c j * bogoliubovBdag S X Y j) (S.cdag i) (bogoliubovB S X Y i),
                mul_assoc (S.c j) (bogoliubovBdag S X Y j) (S.cdag i), bogoliubovBdag_cdag_comm]
              noncomm_ring
        _ = (S.cdag i * S.c j) * (bogoliubovBdag S X Y j * bogoliubovB S X Y i +
              bogoliubovZ X Y i j • (1 : A)) +
            ((if j = i then (1 : A) else 0) - S.cdag i * S.c j) *
              (bogoliubovBdag S X Y j * bogoliubovB S X Y i) := by rw [hBcomm i j, hcanti]
        _ = (if j = i then (1 : A) else 0) * (bogoliubovBdag S X Y j * bogoliubovB S X Y i) +
              (S.cdag i * S.c j) * (bogoliubovZ X Y i j • (1 : A)) := by noncomm_ring
        _ = (if i = j then bogoliubovBdag S X Y j * bogoliubovB S X Y i else 0) +
              bogoliubovZ X Y i j • (S.cdag i * S.c j) := by
            rw [mul_smul_comm, mul_one]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij]
    have hsum_eq : (∑ i, ∑ j, ((S.cdag i * bogoliubovB S X Y i) * (S.c j * bogoliubovBdag S X Y j) +
          (S.c j * bogoliubovBdag S X Y j) * (S.cdag i * bogoliubovB S X Y i))) =
        ∑ i, ∑ j, ((if i = j then bogoliubovBdag S X Y j * bogoliubovB S X Y i else 0) +
          bogoliubovZ X Y i j • (S.cdag i * S.c j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    have hsum_swap : (∑ i, ∑ j, (S.cdag i * bogoliubovB S X Y i) * (S.c j * bogoliubovBdag S X Y j)) +
        (∑ j, ∑ i, (S.c j * bogoliubovBdag S X Y j) * (S.cdag i * bogoliubovB S X Y i)) =
        ∑ i, ∑ j, ((S.cdag i * bogoliubovB S X Y i) * (S.c j * bogoliubovBdag S X Y j) +
          (S.c j * bogoliubovBdag S X Y j) * (S.cdag i * bogoliubovB S X Y i)) := by
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
    have hQ1 : susyMultiQ S X Y * susyMultiQdag S X Y =
        ∑ i, ∑ j, (S.cdag i * bogoliubovB S X Y i) * (S.c j * bogoliubovBdag S X Y j) := by
      unfold susyMultiQ susyMultiQdag
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have hQ2 : susyMultiQdag S X Y * susyMultiQ S X Y =
        ∑ j, ∑ i, (S.c j * bogoliubovBdag S X Y j) * (S.cdag i * bogoliubovB S X Y i) := by
      unfold susyMultiQ susyMultiQdag
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    rw [hQ1, hQ2, hsum_swap, hsum_eq]
    simp_rw [Finset.sum_add_distrib]
    unfold susyMultiHbose susyMultiHfermi
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h2 : susyMultiHbose S X Y * susyMultiQ S X Y - susyMultiQ S X Y * susyMultiHbose S X Y =
      -(∑ i, ∑ j, bogoliubovZ X Y i j • (S.cdag i * bogoliubovB S X Y j)) := by
    have hcomm_term : ∀ j i,
        (bogoliubovBdag S X Y j * bogoliubovB S X Y j) * (S.cdag i * bogoliubovB S X Y i) -
        (S.cdag i * bogoliubovB S X Y i) * (bogoliubovBdag S X Y j * bogoliubovB S X Y j) =
        -(bogoliubovZ X Y i j • (S.cdag i * bogoliubovB S X Y j)) := by
      intro j i
      calc (bogoliubovBdag S X Y j * bogoliubovB S X Y j) * (S.cdag i * bogoliubovB S X Y i) -
            (S.cdag i * bogoliubovB S X Y i) * (bogoliubovBdag S X Y j * bogoliubovB S X Y j)
          = S.cdag i * (bogoliubovBdag S X Y j * (bogoliubovB S X Y j * bogoliubovB S X Y i) -
              (bogoliubovB S X Y i * bogoliubovBdag S X Y j) * bogoliubovB S X Y j) := by
              rw [mul_assoc (bogoliubovBdag S X Y j), ← mul_assoc (bogoliubovB S X Y j),
                bogoliubovB_cdag_comm, ← mul_assoc (bogoliubovBdag S X Y j),
                ← mul_assoc (bogoliubovBdag S X Y j) (S.cdag i), bogoliubovBdag_cdag_comm]
              noncomm_ring
        _ = S.cdag i * (bogoliubovBdag S X Y j * (bogoliubovB S X Y i * bogoliubovB S X Y j) -
              (bogoliubovBdag S X Y j * bogoliubovB S X Y i + bogoliubovZ X Y i j • (1 : A)) *
                bogoliubovB S X Y j) := by rw [hBB j i, hBcomm i j]
        _ = -(bogoliubovZ X Y i j • (S.cdag i * bogoliubovB S X Y j)) := by
              simp only [add_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm]
              noncomm_ring
    have hB1 : susyMultiHbose S X Y * susyMultiQ S X Y =
        ∑ j, ∑ i, (bogoliubovBdag S X Y j * bogoliubovB S X Y j) *
          (S.cdag i * bogoliubovB S X Y i) := by
      unfold susyMultiHbose susyMultiQ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    have hB2 : susyMultiQ S X Y * susyMultiHbose S X Y =
        ∑ i, ∑ j, (S.cdag i * bogoliubovB S X Y i) *
          (bogoliubovBdag S X Y j * bogoliubovB S X Y j) := by
      unfold susyMultiHbose susyMultiQ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have hsum1 : (∑ j, ∑ i, (bogoliubovBdag S X Y j * bogoliubovB S X Y j) *
          (S.cdag i * bogoliubovB S X Y i)) -
        (∑ i, ∑ j, (S.cdag i * bogoliubovB S X Y i) *
          (bogoliubovBdag S X Y j * bogoliubovB S X Y j)) =
        ∑ i, ∑ j, ((bogoliubovBdag S X Y j * bogoliubovB S X Y j) *
            (S.cdag i * bogoliubovB S X Y i) -
          (S.cdag i * bogoliubovB S X Y i) *
            (bogoliubovBdag S X Y j * bogoliubovB S X Y j)) := by
      conv_lhs => lhs; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_sub_distrib]
    rw [hB1, hB2, hsum1]
    simp_rw [hcomm_term, Finset.sum_neg_distrib]
  have h3 : susyMultiHfermi S X Y * susyMultiQ S X Y - susyMultiQ S X Y * susyMultiHfermi S X Y =
      ∑ i, ∑ j, bogoliubovZ X Y i j • (S.cdag i * bogoliubovB S X Y j) := by
    unfold susyMultiHfermi susyMultiQ
    -- Reindex `(i, j, k)`: `[c†_i c_j, c†_k B_k] = δ_{jk} c†_i B_k`.
    have hinner : ∀ i j k,
        bogoliubovZ X Y i j • (S.cdag i * S.c j) * (S.cdag k * bogoliubovB S X Y k) -
        (S.cdag k * bogoliubovB S X Y k) * (bogoliubovZ X Y i j • (S.cdag i * S.c j)) =
        if j = k then bogoliubovZ X Y i j • (S.cdag i * bogoliubovB S X Y k) else 0 := by
      intro i j k
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      have hcanti : S.c j * S.cdag k = (if j = k then (1 : A) else 0) - S.cdag k * S.c j :=
        eq_sub_of_add_eq (S.c_cdag_anticomm j k)
      have hdd : S.cdag k * S.cdag i = -(S.cdag i * S.cdag k) :=
        eq_neg_of_add_eq_zero_left (S.cdag_cdag_anticomm k i)
      have hcomm_c : (S.cdag i * S.c j) * (S.cdag k * bogoliubovB S X Y k) -
          (S.cdag k * bogoliubovB S X Y k) * (S.cdag i * S.c j) =
          if j = k then S.cdag i * bogoliubovB S X Y k else 0 := by
        calc (S.cdag i * S.c j) * (S.cdag k * bogoliubovB S X Y k) -
              (S.cdag k * bogoliubovB S X Y k) * (S.cdag i * S.c j)
            = S.cdag i * (S.c j * S.cdag k) * bogoliubovB S X Y k -
              (S.cdag k * S.cdag i) * (bogoliubovB S X Y k * S.c j) := by
                rw [← mul_assoc (S.cdag k * bogoliubovB S X Y k) (S.cdag i) (S.c j),
                  mul_assoc (S.cdag k) (bogoliubovB S X Y k) (S.cdag i),
                  bogoliubovB_cdag_comm]
                noncomm_ring
          _ = S.cdag i * ((if j = k then (1 : A) else 0) - S.cdag k * S.c j) *
                bogoliubovB S X Y k -
              (-(S.cdag i * S.cdag k)) * (S.c j * bogoliubovB S X Y k) := by
                rw [hcanti, hdd, bogoliubovB_c_comm]
          _ = S.cdag i * (if j = k then (1 : A) else 0) * bogoliubovB S X Y k := by
                noncomm_ring
          _ = if j = k then S.cdag i * bogoliubovB S X Y k else 0 := by
                by_cases hjk : j = k <;> simp [hjk]
      rw [hcomm_c]
      split_ifs <;> simp
    have hsplit : (∑ i, ∑ j, bogoliubovZ X Y i j • (S.cdag i * S.c j)) *
          (∑ k, S.cdag k * bogoliubovB S X Y k) -
        (∑ k, S.cdag k * bogoliubovB S X Y k) *
          (∑ i, ∑ j, bogoliubovZ X Y i j • (S.cdag i * S.c j)) =
        ∑ i, ∑ j, ∑ k,
          (bogoliubovZ X Y i j • (S.cdag i * S.c j) * (S.cdag k * bogoliubovB S X Y k) -
          (S.cdag k * bogoliubovB S X Y k) * (bogoliubovZ X Y i j • (S.cdag i * S.c j))) := by
      have hL : (∑ i, ∑ j, bogoliubovZ X Y i j • (S.cdag i * S.c j)) *
            (∑ k, S.cdag k * bogoliubovB S X Y k) =
          ∑ i, ∑ j, ∑ k,
            (bogoliubovZ X Y i j • (S.cdag i * S.c j) * (S.cdag k * bogoliubovB S X Y k)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      have hR : (∑ k, S.cdag k * bogoliubovB S X Y k) *
            (∑ i, ∑ j, bogoliubovZ X Y i j • (S.cdag i * S.c j)) =
          ∑ i, ∑ j, ∑ k,
            ((S.cdag k * bogoliubovB S X Y k) * (bogoliubovZ X Y i j • (S.cdag i * S.c j))) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [hL, hR, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_sub_distrib]
    rw [hsplit]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hinner]
    simp
  refine ⟨h1, h2, h3, ?_⟩
  calc (susyMultiHbose S X Y + susyMultiHfermi S X Y) * susyMultiQ S X Y -
        susyMultiQ S X Y * (susyMultiHbose S X Y + susyMultiHfermi S X Y)
      = (susyMultiHbose S X Y * susyMultiQ S X Y - susyMultiQ S X Y * susyMultiHbose S X Y) +
        (susyMultiHfermi S X Y * susyMultiQ S X Y - susyMultiQ S X Y * susyMultiHfermi S X Y) := by
          noncomm_ring
    _ = 0 := by rw [h2, h3, neg_add_cancel]

/-- **Family I (`Y = 0, X = R`)**: Unconditional `Q² = 0`, `h_f = R R†`, `h_b = R† R`, and
intertwining `h_f * R = R * h_b` (Eq. 4.38–4.42). -/
theorem susyMulti_familyI
    (R : Matrix (Fin N) (Fin M) ℂ) :
    let h_f := bogoliubovZ R (0 : Matrix (Fin M) (Fin N) ℂ)
    let h_b := Rᴴ * R
    (R * (0 : Matrix (Fin M) (Fin N) ℂ))ᵀ = (R * (0 : Matrix (Fin M) (Fin N) ℂ)) ∧
    h_f = R * Rᴴ ∧
    h_f * R = R * h_b := by
  refine ⟨by simp, ?_, ?_⟩
  · unfold bogoliubovZ
    simp
  · unfold bogoliubovZ
    simp [Matrix.mul_assoc]

/-- **Family II (`X = R, Y = T`)**: Under `Rᵀ * T† = 0` and `R * T = (R * T)ᵀ` (App. B.2,
Eq. 8.47–8.61), `h_f = R R† - Tᵀ T̄` and `h_b = R† R + T T†` obey `h_f * R = R * h_b` and
`T * h_fᵀ + h_b * T = 0`. -/
theorem susyMulti_familyII
    (R : Matrix (Fin N) (Fin M) ℂ) (T : Matrix (Fin M) (Fin N) ℂ)
    (hRT_orth : Rᵀ * Tᴴ = 0) (hRT_symm : (R * T)ᵀ = R * T) :
    let h_f := bogoliubovZ R T
    let h_b := Rᴴ * R + T * Tᴴ
    h_f * R = R * h_b ∧
    T * h_fᵀ + h_b * T = 0 := by
  have hTbarR : T.map star * R = 0 := by
    ext i j
    have h0 : (Rᵀ * Tᴴ)ᵀ i j = 0 := by rw [hRT_orth]; simp
    simpa [Matrix.conjTranspose, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      mul_comm] using h0
  have hRdagTt : Rᴴ * Tᵀ = 0 := by
    ext i j
    have h0 : (T.map star * R) j i = 0 := by rw [hTbarR]; simp
    have h0' : (∑ k, star (T j k) * R k i) = 0 := by
      simpa [Matrix.mul_apply, Matrix.map_apply] using h0
    have hconj := congrArg star h0'
    simp only [map_sum, star_mul', star_star, star_zero] at hconj
    simpa [Matrix.conjTranspose, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using hconj
  have hTRbar : T * R.map star = 0 := by
    ext i j
    have h0 : (Rᴴ * Tᵀ) j i = 0 := by rw [hRdagTt]; simp
    have h0' : (∑ k, star (R k j) * T i k) = 0 := by
      simpa [Matrix.conjTranspose, Matrix.mul_apply, Matrix.transpose_apply] using h0
    simpa [Matrix.mul_apply, Matrix.map_apply, mul_comm] using h0'
  have hRT_Tdag : (R * T) * Tᴴ = 0 := by
    calc (R * T) * Tᴴ
        = (R * T)ᵀ * Tᴴ := by rw [hRT_symm]
      _ = (Tᵀ * Rᵀ) * Tᴴ := by rw [Matrix.transpose_mul]
      _ = Tᵀ * (Rᵀ * Tᴴ) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hRT_orth, Matrix.mul_zero]
  have hRdag_RT : Rᴴ * (R * T) = 0 := by
    calc Rᴴ * (R * T)
        = Rᴴ * (R * T)ᵀ := by rw [hRT_symm]
      _ = Rᴴ * (Tᵀ * Rᵀ) := by rw [Matrix.transpose_mul]
      _ = (Rᴴ * Tᵀ) * Rᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hRdagTt, Matrix.zero_mul]
  constructor
  · dsimp only [bogoliubovZ]
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc Tᵀ (T.map star) R, hTbarR, Matrix.mul_zero,
      sub_zero, ← Matrix.mul_assoc R T Tᴴ, hRT_Tdag, add_zero, Matrix.mul_assoc]
  · dsimp only [bogoliubovZ]
    have hft : (R * Rᴴ - Tᵀ * T.map star)ᵀ = R.map star * Rᵀ - Tᴴ * T := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      ext i j
      simp [Matrix.conjTranspose, Matrix.mul_apply, Matrix.map_apply, mul_comm]
    rw [hft, Matrix.mul_sub, Matrix.add_mul, ← Matrix.mul_assoc T (R.map star) Rᵀ, hTRbar,
      Matrix.zero_mul, zero_sub, Matrix.mul_assoc Rᴴ R T, hRdag_RT, zero_add,
      Matrix.mul_assoc T Tᴴ T, neg_add_cancel]

/-- T16 non-commutativity witnesses for `Matrix (Fin N) (Fin N) ℂ` and `OSpMat 1 1 ℂ`. -/
theorem matrix_fin_C_noncomm {N : ℕ} (hN : 1 < N) :
    ∃ A B : Matrix (Fin N) (Fin N) ℂ, A * B ≠ B * A := by
  let i0 : Fin N := ⟨0, lt_trans Nat.zero_lt_one hN⟩
  let i1 : Fin N := ⟨1, hN⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨Matrix.single i0 i1 1, Matrix.single i1 i0 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i0 i0) h
  simp [Matrix.mul_apply, Matrix.single, hne, hne.symm] at h00

end BogoliubovAndMultiModeSUSY

end InfoGeometry.Algebraic.OrthosymplecticSuperOscillatorBridge
