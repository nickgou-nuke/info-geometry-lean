/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.GrandUnification.RiemannThetaSiegel
import InfoGeometry.GrandUnification.MTheoryComplexTorus
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Siegel Modular Actions, Riemann Theta Addition Theorem, Jacobi Doubling, and Jacobian Torus

Extends `InfoGeometry.GrandUnification.RiemannThetaSiegel` and
`InfoGeometry.GrandUnification.MTheoryComplexTorus`:

1. **Siegel Upper Half-Space Actions (`SiegelOperations`, `SymplecticGroupAndGenerators`):**
   - `twoMulSiegel`, `siegelTShift`, `siegelCongruence`, and `siegelNegInv` (`Ω ↦ -Ω⁻¹`,
     proving `IsUnit Ω.val` and `((-Ω.val⁻¹).map Complex.im).PosDef`).
   - `IsSymplecticInt` (`Mᵀ J M = J`), group closure (`1`, `*`), generator membership
     (`spTShift`, `spCongruence`, `symplecticJ`), and explicit `2×2` non-commutativity witness.
2. **Riemann's Genus-`g` Theta Addition Theorem (`RiemannAdditionTheorem`):**
   - `riemannTheta_mul_eq_sum_halfChar`: proves for every genus `g` and `z₁ z₂ : Fin g → ℂ`,
     `ϑ[0,0](z₁ | Ω) * ϑ[0,0](z₂ | Ω) = ∑ δ, ϑ[δ/2, 0](z₁+z₂ | 2Ω) * ϑ[δ/2, 0](z₁-z₂ | 2Ω)`.
3. **Modular Transformation & 1D Jacobi Theta Identities (`ModularTransformations`):**
   - Genus-`g` `riemannTheta_T_shift_char`, `riemannTheta_T_shift_invariant`, and
     `riemannTheta_congruence`.
   - Genus-1 `jacobiTheta₂` / `jacobiTheta` bridges, `riemannTheta_one_S_inversion`,
     `riemannTheta_principal_S_inversion`, `T`/`S` laws for `theta3`, `theta4`, `theta2`,
     Landen doubling formulas, and the Jacobi quartic identity `θ₃⁴ = θ₄⁴ + θ₂⁴`.
4. **Complex Jacobian Torus `ℂ^g / (ℤ^g + Ω ℤ^g)` (`JacobianTorusAndAutomorphy`):**
   - Explicit `ℝ`-linear isomorphism `siegelRealEquiv`, `DiscreteTopology` & `IsZLattice ℝ`
     instances for `siegelPeriodLattice Ω`, compact connected `T2` quotient `JacobianTorus Ω`,
     and combined theta automorphy cocycle `riemannTheta_period_cocycle`.
-/

noncomputable section

namespace InfoGeometry.GrandUnification.SiegelModularAndAddition

open scoped BigOperators Matrix ComplexConjugate UpperHalfPlane
open Matrix Complex Real
open InfoGeometry.GrandUnification
open InfoGeometry.GrandUnification.RiemannThetaSiegel

section SiegelOperations

/-- Period doubling `Ω ↦ 2 • Ω` preserving `SiegelUpperHalfSpace g`. -/
def twoMulSiegel {g : ℕ} (Ω : SiegelUpperHalfSpace g) : SiegelUpperHalfSpace g :=
  ⟨(2 : ℂ) • Ω.val, by
    refine ⟨?_, ?_⟩
    · ext i j
      simp [Matrix.IsSymm.apply Ω.isSymm i j]
    · have him : ((2 : ℂ) • Ω.val).map Complex.im = (2 : ℝ) • (Ω.val.map Complex.im) := by
        ext i j
        simp [Complex.mul_im]
      rw [him]
      exact Ω.imPosDef.smul (by norm_num : (0 : ℝ) < 2)⟩

@[simp]
theorem twoMulSiegel_val {g : ℕ} (Ω : SiegelUpperHalfSpace g) :
    (twoMulSiegel Ω).val = (2 : ℂ) • Ω.val :=
  rfl

/-- Integral symmetric Siegel translation `Ω ↦ Ω + S`. -/
def siegelTShift {g : ℕ} (Ω : SiegelUpperHalfSpace g) (S : Matrix (Fin g) (Fin g) ℤ)
    (hSymm : S.IsSymm) : SiegelUpperHalfSpace g :=
  ⟨Ω.val + S.map Int.cast, by
    refine ⟨?_, ?_⟩
    · ext i j
      simp [Matrix.IsSymm.apply Ω.isSymm i j, Matrix.IsSymm.apply hSymm i j]
    · have him : (Ω.val + S.map Int.cast).map Complex.im = Ω.val.map Complex.im := by
        ext i j
        simp
      rw [him]
      exact Ω.imPosDef⟩

@[simp]
theorem siegelTShift_val {g : ℕ} (Ω : SiegelUpperHalfSpace g) (S : Matrix (Fin g) (Fin g) ℤ)
    (hSymm : S.IsSymm) :
    (siegelTShift Ω S hSymm).val = Ω.val + S.map Int.cast :=
  rfl

/-- Integral congruence `Ω ↦ Uᵀ * Ω * U` for `U ∈ GL_g(ℤ)`. -/
def siegelCongruence {g : ℕ} (Ω : SiegelUpperHalfSpace g) (U : Matrix (Fin g) (Fin g) ℤ)
    (hdet : IsUnit U.det) : SiegelUpperHalfSpace g :=
  ⟨(U.map Int.cast)ᵀ * Ω.val * U.map Int.cast, by
    let UC : Matrix (Fin g) (Fin g) ℂ := U.map Int.cast
    let UR : Matrix (Fin g) (Fin g) ℝ := U.map Int.cast
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Ω.isSymm.eq, Matrix.mul_assoc]
    · have him : (UCᵀ * Ω.val * UC).map Complex.im = URᴴ * (Ω.val.map Complex.im) * UR := by
        ext i j
        simp only [UC, UR, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.transpose_apply, Complex.im_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        simp [Complex.mul_im]
      rw [him]
      have hdetR : UR.det ≠ 0 := by
        have hmap : UR.det = (U.det : ℝ) := by
          simpa [UR] using (RingHom.map_det (Int.castRingHom ℝ) U).symm
        rcases Int.isUnit_iff.mp hdet with h1 | hm1
        · simp [hmap, h1]
        · simp [hmap, hm1]
      have hinj : Function.Injective UR.mulVec := Matrix.mulVec_injective_of_det_ne_zero hdetR
      exact Ω.imPosDef.conjTranspose_mul_mul_same hinj⟩

@[simp]
theorem siegelCongruence_val {g : ℕ} (Ω : SiegelUpperHalfSpace g) (U : Matrix (Fin g) (Fin g) ℤ)
    (hdet : IsUnit U.det) :
    (siegelCongruence Ω U hdet).val = (U.map Int.cast)ᵀ * Ω.val * U.map Int.cast :=
  rfl

/-- Every Siegel upper-half-space period matrix `Ω.val` has injective action and is a unit. -/
theorem siegel_val_mulVec_injective {g : ℕ} (Ω : SiegelUpperHalfSpace g) :
    Function.Injective Ω.val.mulVec := by
  intro v₁ v₂ hEq
  rw [← sub_eq_zero]
  set v : Fin g → ℂ := v₁ - v₂
  have hv0 : Ω.val *ᵥ v = 0 := by
    dsimp [v]
    rw [Matrix.mulVec_sub, hEq, sub_self]
  by_contra hne
  have hpos := (siegelHermitian_pos_iff_imPosDef Ω.val Ω.isSymm).mpr Ω.imPosDef v hne
  simp [symplecticForm, siegelGraph, hv0, star_zero] at hpos

theorem siegel_val_det_ne_zero {g : ℕ} (Ω : SiegelUpperHalfSpace g) : Ω.val.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hv_ne ((siegel_val_mulVec_injective Ω) (by simpa [Matrix.mulVec_zero] using hv0))

theorem siegel_val_isUnit {g : ℕ} (Ω : SiegelUpperHalfSpace g) : IsUnit Ω.val :=
  (Matrix.isUnit_iff_isUnit_det Ω.val).mpr (isUnit_iff_ne_zero.mpr (siegel_val_det_ne_zero Ω))

/-- Modular inversion `Ω ↦ -Ω⁻¹` on `SiegelUpperHalfSpace g`. -/
def siegelNegInv {g : ℕ} (Ω : SiegelUpperHalfSpace g) : SiegelUpperHalfSpace g :=
  ⟨-Ω.val⁻¹, by
    have hunit : IsUnit Ω.val.det := isUnit_iff_ne_zero.mpr (siegel_val_det_ne_zero Ω)
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, Ω.isSymm.eq]
    · have hMSymm : ((-Ω.val⁻¹).map Complex.im).IsSymm := by
        ext i j
        have hs : (-Ω.val⁻¹).IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, Ω.isSymm.eq]
        simp [Matrix.IsSymm.apply hs i j]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hMSymm fun x hx => ?_
      let vx : Fin g → ℂ := fun j => (x j : ℂ)
      have hvx : vx ≠ 0 := by
        intro h0
        apply hx
        ext j
        have hj := congrArg Complex.re (congrFun h0 j)
        simpa [vx] using hj
      let w : Fin g → ℂ := Ω.val⁻¹ *ᵥ vx
      have hΩw : Ω.val *ᵥ w = vx := by
        dsimp [w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hvx
        rw [← hΩw, hw0, Matrix.mulVec_zero]
      have hpos := (siegelHermitian_pos_iff_imPosDef Ω.val Ω.isSymm).mpr Ω.imPosDef w hw_ne
      have him_eq :
          x ⬝ᵥ ((-Ω.val⁻¹).map Complex.im *ᵥ x) =
            (1 / 2 : ℝ) * (Complex.I * symplecticForm (star w, star (Ω.val *ᵥ w)) (siegelGraph Ω.val w)).re := by
        have hLHS :
            x ⬝ᵥ ((-Ω.val⁻¹).map Complex.im *ᵥ x) = (star vx ⬝ᵥ ((-Ω.val⁻¹) *ᵥ vx)).im := by
          simp only [vx, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
            Complex.conj_ofReal, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, zero_add]
        have hZ : star vx ⬝ᵥ ((-Ω.val⁻¹) *ᵥ vx) = -(star (Ω.val *ᵥ w) ⬝ᵥ w) := by
          rw [Matrix.neg_mulVec, hΩw, dotProduct_neg]
        have hRHS :
            (Complex.I * symplecticForm (star w, star (Ω.val *ᵥ w)) (siegelGraph Ω.val w)).re =
              -2 * (star (Ω.val *ᵥ w) ⬝ᵥ w).im := by
          dsimp [symplecticForm, siegelGraph]
          have hpair : star (Ω.val *ᵥ w) ⬝ᵥ w - (Ω.val *ᵥ w) ⬝ᵥ star w =
              star (Ω.val *ᵥ w) ⬝ᵥ w - star (star (Ω.val *ᵥ w) ⬝ᵥ w) := by
            congr 1
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
          rw [hpair]
          have hIim : ∀ c : ℂ, (Complex.I * (c - star c)).re = -2 * c.im := by
            intro c
            simp [Complex.mul_re]
            ring
          exact hIim _
        rw [hLHS, hZ, Complex.neg_im, hRHS]
        ring
      rw [star_trivial, him_eq]
      linarith⟩

@[simp]
theorem siegelNegInv_val {g : ℕ} (Ω : SiegelUpperHalfSpace g) :
    (siegelNegInv Ω).val = -Ω.val⁻¹ :=
  rfl

end SiegelOperations

section SymplecticGroupAndGenerators

/-- Canonical integral symplectic form `J = [[0, I], [-I, 0]]` on `ℤ^(g ⊕ g)`. -/
def symplecticJ (g : ℕ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Membership predicate in the integral Siegel modular group `Sp(2g, ℤ)`. -/
def IsSymplecticInt {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  Mᵀ * symplecticJ g * M = symplecticJ g

theorem isSymplecticInt_one (g : ℕ) :
    IsSymplecticInt (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := by
  simp [IsSymplecticInt]

theorem isSymplecticInt_mul {g : ℕ}
    {M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h₁ : IsSymplecticInt M₁) (h₂ : IsSymplecticInt M₂) :
    IsSymplecticInt (M₁ * M₂) := by
  unfold IsSymplecticInt at *
  calc
    (M₁ * M₂)ᵀ * symplecticJ g * (M₁ * M₂)
        = M₂ᵀ * (M₁ᵀ * symplecticJ g * M₁) * M₂ := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = M₂ᵀ * symplecticJ g * M₂ := by rw [h₁]
    _ = symplecticJ g := h₂

/-- Symplectic translation block matrix `[[I, S], [0, I]]` in `Sp(2g, ℤ)`. -/
def spTShift {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  Matrix.fromBlocks 1 S 0 1

/-- Symplectic congruence block matrix `[[Uinvᵀ, 0], [0, U]]` in `Sp(2g, ℤ)`. -/
def spCongruence {g : ℕ} (U Uinv : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  Matrix.fromBlocks Uinvᵀ 0 0 U

theorem isSymplecticInt_symplecticJ (g : ℕ) : IsSymplecticInt (symplecticJ g) := by
  unfold IsSymplecticInt symplecticJ
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

theorem isSymplecticInt_spTShift {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ) (hS : S.IsSymm) :
    IsSymplecticInt (spTShift S) := by
  unfold IsSymplecticInt spTShift symplecticJ
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hS.eq]

theorem isSymplecticInt_spCongruence {g : ℕ} (U Uinv : Matrix (Fin g) (Fin g) ℤ)
    (hU : Uinv * U = 1) :
    IsSymplecticInt (spCongruence U Uinv) := by
  have hUT : Uᵀ * Uinvᵀ = 1 := by
    rw [← Matrix.transpose_mul, hU, Matrix.transpose_one]
  unfold IsSymplecticInt spCongruence symplecticJ
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hU, hUT]

/-- Non-commutativity witness for `Sp(2, ℤ)` generators: `spTShift 1` does not commute with
`symplecticJ 1`. -/
theorem spTShift_mul_symplecticJ_ne_comm :
    spTShift (1 : Matrix (Fin 1) (Fin 1) ℤ) * symplecticJ 1 ≠
      symplecticJ 1 * spTShift (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ =>
    M (Sum.inl 0) (Sum.inl 0)) h
  revert h00
  decide

end SymplecticGroupAndGenerators

section RiemannAdditionTheorem

/-- Half-integer binary characteristic `δ / 2 ∈ {0, 1/2}^g`. -/
def halfChar {g : ℕ} (δ : Fin g → Bool) : Fin g → ℝ :=
  fun j => if δ j then (1 / 2 : ℝ) else 0

/-- Coordinate-level parity-sum bijection `ℤ × ℤ ≃ Bool × ℤ × ℤ` via
`((p + q + b), (p - q))` (so `n₁ + n₂ = 2p + b` and `n₁ - n₂ = 2q + b`). -/
private def intPairParityEquiv : ℤ × ℤ ≃ Bool × ℤ × ℤ where
  toFun nm :=
    let b : Bool := ((nm.1 - nm.2) % 2 ≠ 0)
    let d : ℤ := if b then 1 else 0
    (b, (nm.1 + nm.2 - d) / 2, (nm.1 - nm.2 - d) / 2)
  invFun pq :=
    let d : ℤ := if pq.1 then 1 else 0
    (pq.2.1 + pq.2.2 + d, pq.2.1 - pq.2.2)
  left_inv nm := by
    rcases nm with ⟨n₁, n₂⟩
    dsimp only
    by_cases h : (n₁ - n₂) % 2 ≠ 0 <;> ext <;> simp [h] <;> omega
  right_inv pq := by
    rcases pq with ⟨b, p, q⟩
    cases b <;> dsimp only <;> ext <;> simp <;> omega

/-- Parity-sum bijection across `Fin g`: decomposes `(n₁, n₂) : (Fin g → ℤ) × (Fin g → ℤ)`
uniquely into parity vector `δ : Fin g → Bool` and `(p, q) : (Fin g → ℤ) × (Fin g → ℤ)` via
`n₁ = p + q + δ` and `n₂ = p - q`. -/
private def paritySplitEquiv (g : ℕ) :
    ((Fin g → ℤ) × (Fin g → ℤ)) ≃ (Fin g → Bool) × ((Fin g → ℤ) × (Fin g → ℤ)) where
  toFun nm :=
    (fun j => (intPairParityEquiv (nm.1 j, nm.2 j)).1,
      (fun j => (intPairParityEquiv (nm.1 j, nm.2 j)).2.1,
       fun j => (intPairParityEquiv (nm.1 j, nm.2 j)).2.2))
  invFun s :=
    (fun j => (intPairParityEquiv.symm (s.1 j, s.2.1 j, s.2.2 j)).1,
     fun j => (intPairParityEquiv.symm (s.1 j, s.2.1 j, s.2.2 j)).2)
  left_inv nm := by
    ext j
    · exact congrArg Prod.fst (intPairParityEquiv.left_inv (nm.1 j, nm.2 j))
    · exact congrArg Prod.snd (intPairParityEquiv.left_inv (nm.1 j, nm.2 j))
  right_inv s := by
    rcases s with ⟨δ, p, q⟩
    ext j
    · exact congrArg Prod.fst (intPairParityEquiv.right_inv (δ j, p j, q j))
    · exact congrArg (fun t => t.2.1) (intPairParityEquiv.right_inv (δ j, p j, q j))
    · exact congrArg (fun t => t.2.2) (intPairParityEquiv.right_inv (δ j, p j, q j))

/-- **Riemann's Genus-`g` Theta Addition Formula:**
`ϑ[0,0](z₁ | Ω) * ϑ[0,0](z₂ | Ω) = ∑ δ, ϑ[δ/2, 0](z₁+z₂ | 2Ω) * ϑ[δ/2, 0](z₁-z₂ | 2Ω)`. -/
theorem riemannTheta_mul_eq_sum_halfChar {g : ℕ} (z₁ z₂ : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) :
    riemannTheta 0 0 z₁ Ω * riemannTheta 0 0 z₂ Ω =
      ∑ δ : Fin g → Bool,
        riemannTheta (halfChar δ) 0 (z₁ + z₂) (twoMulSiegel Ω) *
          riemannTheta (halfChar δ) 0 (z₁ - z₂) (twoMulSiegel Ω) := by
  have hterm : ∀ (δ : Fin g → Bool) (p q : Fin g → ℤ),
      let n₁ : Fin g → ℤ := fun j => p j + q j + (if δ j then 1 else 0)
      let n₂ : Fin g → ℤ := fun j => p j - q j
      riemannThetaTerm (0 : Fin g → ℝ) 0 z₁ Ω n₁ * riemannThetaTerm (0 : Fin g → ℝ) 0 z₂ Ω n₂ =
        riemannThetaTerm (halfChar δ) 0 (z₁ + z₂) (twoMulSiegel Ω) p *
          riemannThetaTerm (halfChar δ) 0 (z₁ - z₂) (twoMulSiegel Ω) q := by
    intro δ p q n₁ n₂
    dsimp [riemannThetaTerm, twoMulSiegel, halfChar]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    let u₁ : Fin g → ℂ := fun j => ((n₁ j : ℝ) : ℂ)
    let u₂ : Fin g → ℂ := fun j => ((n₂ j : ℝ) : ℂ)
    let vp : Fin g → ℂ := fun j => (((p j : ℝ) + if δ j = true then (1 / 2 : ℝ) else 0 : ℝ) : ℂ)
    let vq : Fin g → ℂ := fun j => (((q j : ℝ) + if δ j = true then (1 / 2 : ℝ) else 0 : ℝ) : ℂ)
    have hu1 : u₁ = vp + vq := by
      ext j
      cases hδ : δ j
      · simp [u₁, vp, vq, n₁, hδ]
      · simp [u₁, vp, vq, n₁, hδ]; norm_num; ring
    have hu2 : u₂ = vp - vq := by
      ext j
      cases hδ : δ j
      · simp [u₂, vp, vq, n₂, hδ]
      · simp [u₂, vp, vq, n₂, hδ]
    have hsym : vp ⬝ᵥ (Ω.val *ᵥ vq) = vq ⬝ᵥ (Ω.val *ᵥ vp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose Ω.val vp, Ω.isSymm.eq, dotProduct_comm]
    have hq12 :
        u₁ ⬝ᵥ (Ω.val *ᵥ u₁) + u₂ ⬝ᵥ (Ω.val *ᵥ u₂) =
          vp ⬝ᵥ (((2 : ℂ) • Ω.val) *ᵥ vp) + vq ⬝ᵥ (((2 : ℂ) • Ω.val) *ᵥ vq) := by
      simp only [hu1, hu2, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, dotProduct_add,
        sub_dotProduct, dotProduct_sub, hsym, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    have hl12 :
        u₁ ⬝ᵥ z₁ + u₂ ⬝ᵥ z₂ = vp ⬝ᵥ (z₁ + z₂) + vq ⬝ᵥ (z₁ - z₂) := by
      rw [hu1, hu2, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
      ring
    simp only [add_zero]
    change Complex.I * Real.pi * (u₁ ⬝ᵥ (Ω.val *ᵥ u₁)) + 2 * Real.pi * Complex.I * (u₁ ⬝ᵥ z₁) +
        (Complex.I * Real.pi * (u₂ ⬝ᵥ (Ω.val *ᵥ u₂)) + 2 * Real.pi * Complex.I * (u₂ ⬝ᵥ z₂)) =
      Complex.I * Real.pi * (vp ⬝ᵥ (((2 : ℂ) • Ω.val) *ᵥ vp)) +
          2 * Real.pi * Complex.I * (vp ⬝ᵥ (z₁ + z₂)) +
        (Complex.I * Real.pi * (vq ⬝ᵥ (((2 : ℂ) • Ω.val) *ᵥ vq)) +
          2 * Real.pi * Complex.I * (vq ⬝ᵥ (z₁ - z₂)))
    linear_combination Complex.I * Real.pi * hq12 + 2 * Real.pi * Complex.I * hl12
  have hLHS_sum :
      Summable fun nm : (Fin g → ℤ) × (Fin g → ℤ) =>
        riemannThetaTerm 0 0 z₁ Ω nm.1 * riemannThetaTerm 0 0 z₂ Ω nm.2 :=
    summable_mul_of_summable_norm
      (riemannTheta_norm_summable 0 0 z₁ Ω) (riemannTheta_norm_summable 0 0 z₂ Ω)
  have hLHS :
      riemannTheta 0 0 z₁ Ω * riemannTheta 0 0 z₂ Ω =
        ∑' nm : (Fin g → ℤ) × (Fin g → ℤ),
          riemannThetaTerm 0 0 z₁ Ω nm.1 * riemannThetaTerm 0 0 z₂ Ω nm.2 := by
    unfold riemannTheta
    exact tsum_mul_tsum_of_summable_norm
      (riemannTheta_norm_summable 0 0 z₁ Ω) (riemannTheta_norm_summable 0 0 z₂ Ω)
  let rhsTerm : (Fin g → Bool) × ((Fin g → ℤ) × (Fin g → ℤ)) → ℂ := fun s =>
    riemannThetaTerm (halfChar s.1) 0 (z₁ + z₂) (twoMulSiegel Ω) s.2.1 *
      riemannThetaTerm (halfChar s.1) 0 (z₁ - z₂) (twoMulSiegel Ω) s.2.2
  have hMatch : ∀ s,
      rhsTerm s =
        riemannThetaTerm 0 0 z₁ Ω ((paritySplitEquiv g).symm s).1 *
          riemannThetaTerm 0 0 z₂ Ω ((paritySplitEquiv g).symm s).2 := by
    rintro ⟨δ, p, q⟩
    exact (hterm δ p q).symm
  have hRHS_sum : Summable rhsTerm := by
    have hcomp :
        rhsTerm = (fun nm : (Fin g → ℤ) × (Fin g → ℤ) =>
            riemannThetaTerm 0 0 z₁ Ω nm.1 * riemannThetaTerm 0 0 z₂ Ω nm.2) ∘
          (paritySplitEquiv g).symm := funext hMatch
    rw [hcomp]
    exact (paritySplitEquiv g).symm.summable_iff.mpr hLHS_sum
  have hRHS :
      (∑ δ : Fin g → Bool,
          riemannTheta (halfChar δ) 0 (z₁ + z₂) (twoMulSiegel Ω) *
            riemannTheta (halfChar δ) 0 (z₁ - z₂) (twoMulSiegel Ω)) =
        ∑' s, rhsTerm s := by
    have htsum_eq : ∀ δ : Fin g → Bool,
        riemannTheta (halfChar δ) 0 (z₁ + z₂) (twoMulSiegel Ω) *
            riemannTheta (halfChar δ) 0 (z₁ - z₂) (twoMulSiegel Ω) =
          ∑' pq : (Fin g → ℤ) × (Fin g → ℤ), rhsTerm (δ, pq) := fun δ =>
      tsum_mul_tsum_of_summable_norm
        (riemannTheta_norm_summable (halfChar δ) 0 (z₁ + z₂) (twoMulSiegel Ω))
        (riemannTheta_norm_summable (halfChar δ) 0 (z₁ - z₂) (twoMulSiegel Ω))
    simp_rw [htsum_eq]
    rw [← tsum_fintype (L := SummationFilter.unconditional _)
        (fun δ : Fin g → Bool => ∑' pq : (Fin g → ℤ) × (Fin g → ℤ), rhsTerm (δ, pq)),
      ← hRHS_sum.tsum_prod']
    exact fun δ => hRHS_sum.comp_injective fun _ _ h => (Prod.mk.inj h).2
  rw [hLHS, hRHS]
  exact (((paritySplitEquiv g).symm.tsum_eq
    (fun nm => riemannThetaTerm 0 0 z₁ Ω nm.1 * riemannThetaTerm 0 0 z₂ Ω nm.2)).symm).trans
    (tsum_congr fun s => (hMatch s).symm)

end RiemannAdditionTheorem

section ModularTransformations

private theorem int_symm_quad_mod_two {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ)
    (hSymm : S.IsSymm) (n : Fin g → ℤ) :
    ∃ k : ℤ, (∑ i : Fin g, ∑ j : Fin g, n i * S i j * n j) =
      2 * k + ∑ i : Fin g, S i i * n i := by
  have hdiag : ∀ i : Fin g, ∃ m : ℤ, n i * S i i * n i = 2 * m + S i i * n i := by
    intro i
    refine ⟨S i i * ((n i * (n i - 1)) / 2), ?_⟩
    have heven : 2 ∣ n i * (n i - 1) := Int.even_mul_pred_self (n i) |>.two_dvd
    have hmul := Int.mul_ediv_cancel' heven
    calc
      n i * S i i * n i = S i i * (n i * (n i - 1)) + S i i * n i := by ring
      _ = S i i * (2 * (n i * (n i - 1) / 2)) + S i i * n i := by rw [hmul]
      _ = 2 * (S i i * (n i * (n i - 1) / 2)) + S i i * n i := by ring
  -- Split square sum into diagonal and unordered pairs `{i, j}` with `i < j`:
  have hsplit : (∑ i : Fin g, ∑ j : Fin g, n i * S i j * n j) =
      (∑ i : Fin g, n i * S i i * n i) +
        2 * ∑ i : Fin g, ∑ j ∈ Finset.univ.filter (fun j : Fin g => i < j), n i * S i j * n j := by
    have hdecomp : ∀ i : Fin g, (∑ j : Fin g, n i * S i j * n j) =
        n i * S i i * n i +
          (∑ j ∈ Finset.univ.filter (fun j : Fin g => i < j), n i * S i j * n j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin g => j < i), n i * S i j * n j) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hpart : Finset.univ.erase i =
          (Finset.univ.filter (fun j : Fin g => i < j)) ∪
            (Finset.univ.filter (fun j : Fin g => j < i)) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and, ne_iff_lt_or_gt]
        tauto
      rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2)]
      ring
    simp_rw [hdecomp, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin g, ∑ j ∈ Finset.univ.filter (fun j : Fin g => j < i), n i * S i j * n j) =
          ∑ i : Fin g, ∑ j ∈ Finset.univ.filter (fun j : Fin g => i < j), n i * S i j * n j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [Matrix.IsSymm.apply hSymm j i]
        ring
      · rfl
    rw [hswap]
    ring
  choose m hm using hdiag
  refine ⟨(∑ i : Fin g, m i) +
      ∑ i : Fin g, ∑ j ∈ Finset.univ.filter (fun j : Fin g => i < j), n i * S i j * n j, ?_⟩
  rw [hsplit]
  have hds : (∑ i : Fin g, n i * S i i * n i) = ∑ i : Fin g, (2 * m i + S i i * n i) :=
    Finset.sum_congr rfl fun i _ => hm i
  rw [hds, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- General Siegel `T`-shift `Ω ↦ Ω + S` for symmetric integer `S` shifts the lower characteristic
to `(diag S) / 2`. -/
theorem riemannTheta_T_shift_char {g : ℕ} (z : Fin g → ℂ) (Ω : SiegelUpperHalfSpace g)
    (S : Matrix (Fin g) (Fin g) ℤ) (hSymm : S.IsSymm) :
    riemannTheta 0 0 z (siegelTShift Ω S hSymm) =
      riemannTheta 0 (fun i => (S i i : ℝ) / 2) z Ω := by
  unfold riemannTheta
  refine tsum_congr fun n => ?_
  dsimp [riemannThetaTerm]
  have hmod := int_symm_quad_mod_two S hSymm n
  rcases hmod with ⟨k, hk⟩
  have hexp :
      Complex.I * Real.pi * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ
          ((siegelTShift Ω S hSymm).val *ᵥ fun j => ((n j : ℝ) : ℂ))) +
        2 * Real.pi * Complex.I * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ z) =
      (2 * Real.pi * Complex.I * (k : ℂ)) +
        (Complex.I * Real.pi * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ (Ω.val *ᵥ fun j => ((n j : ℝ) : ℂ))) +
          2 * Real.pi * Complex.I *
            ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + ((S j j : ℝ) / 2 : ℝ))) := by
    have hquadS :
        ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ ((S.map Int.cast : Matrix (Fin g) (Fin g) ℂ) *ᵥ
            fun j => ((n j : ℝ) : ℂ))) =
          ((2 * k + ∑ i : Fin g, S i i * n i : ℤ) : ℂ) := by
      rw [← hk]
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm]
    have hsplit_quad :
        ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ
            ((siegelTShift Ω S hSymm).val *ᵥ fun j => ((n j : ℝ) : ℂ))) =
          ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ (Ω.val *ᵥ fun j => ((n j : ℝ) : ℂ))) +
            ((2 * k + ∑ i : Fin g, S i i * n i : ℤ) : ℂ) := by
      rw [siegelTShift_val, Matrix.add_mulVec, dotProduct_add, hquadS]
    have hsplit_lin :
        ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + ((S j j : ℝ) / 2 : ℝ)) =
          ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ z) +
            ((∑ i : Fin g, S i i * n i : ℤ) : ℂ) / 2 := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib, Complex.ofReal_div,
        Complex.ofReal_intCast, Complex.ofReal_ofNat]
      congr 1
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsplit_quad, hsplit_lin]
    push_cast
    ring
  simp only [add_zero]
  change Complex.exp (Complex.I * Real.pi * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ
      ((siegelTShift Ω S hSymm).val *ᵥ fun j => ((n j : ℝ) : ℂ))) +
      2 * Real.pi * Complex.I * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ z)) = _
  rw [hexp, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Exact Siegel `T`-shift invariance when the integer symmetric matrix `S` has even diagonal. -/
theorem riemannTheta_T_shift_invariant {g : ℕ} (z : Fin g → ℂ) (Ω : SiegelUpperHalfSpace g)
    (S : Matrix (Fin g) (Fin g) ℤ) (hSymm : S.IsSymm) (hEven : ∀ i : Fin g, Even (S i i)) :
    riemannTheta 0 0 z (siegelTShift Ω S hSymm) = riemannTheta 0 0 z Ω := by
  rw [riemannTheta_T_shift_char]
  unfold riemannTheta
  refine tsum_congr fun n => ?_
  dsimp [riemannThetaTerm]
  simp only [add_zero]
  let m : Fin g → ℤ := fun j => (hEven j).choose
  have hshift :
      (2 * Real.pi * Complex.I *
          ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + (((S j j : ℝ) / 2 : ℝ) : ℂ))) =
        (2 * Real.pi * Complex.I * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ z)) +
          ((∑ j : Fin g, n j * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hdiag :
        ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + (((S j j : ℝ) / 2 : ℝ) : ℂ)) =
          ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ z) +
            ((∑ j : Fin g, n j * m j : ℤ) : ℂ) := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib]
      congr 1
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm : S j j = 2 * m j := by
        have h := (hEven j).choose_spec
        dsimp only [m]
        omega
      have hSc : (S j j : ℂ) = 2 * (m j : ℂ) := by exact_mod_cast hm
      conv_lhs => rw [hSc]
      ring
    rw [hdiag]
    ring
  rw [show Complex.I * Real.pi *
        ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ (Ω.val *ᵥ fun j => ((n j : ℝ) : ℂ))) +
      2 * Real.pi * Complex.I *
        ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + (((S j j : ℝ) / 2 : ℝ) : ℂ)) =
      (Complex.I * Real.pi *
          ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ (Ω.val *ᵥ fun j => ((n j : ℝ) : ℂ))) +
        2 * Real.pi * Complex.I * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ z)) +
        ((∑ j : Fin g, n j * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      linear_combination hshift,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `GL_g(ℤ)` congruence invariance of `riemannTheta 0 0`:
`ϑ[0,0](Uᵀ z | Uᵀ Ω U) = ϑ[0,0](z | Ω)`. -/
theorem riemannTheta_congruence {g : ℕ} (z : Fin g → ℂ) (Ω : SiegelUpperHalfSpace g)
    (U : Matrix (Fin g) (Fin g) ℤ) (hdet : IsUnit U.det) :
    riemannTheta 0 0 ((U.map Int.cast)ᵀ *ᵥ z) (siegelCongruence Ω U hdet) =
      riemannTheta 0 0 z Ω := by
  let UC : Matrix (Fin g) (Fin g) ℂ := U.map Int.cast
  have hunit : IsUnit U.det := hdet
  obtain ⟨Uinv, hUl, hUr⟩ : ∃ Uinv : Matrix (Fin g) (Fin g) ℤ, Uinv * U = 1 ∧ U * Uinv = 1 := by
    rcases Int.isUnit_iff.mp hunit with h1 | hm1
    · refine ⟨U.adjugate, ?_, ?_⟩
      · simpa [h1] using U.adjugate_mul
      · simpa [h1] using U.mul_adjugate
    · refine ⟨-U.adjugate, ?_, ?_⟩
      · rw [Matrix.neg_mul]
        simpa [hm1] using congrArg Neg.neg U.adjugate_mul
      · rw [Matrix.mul_neg]
        simpa [hm1] using congrArg Neg.neg U.mul_adjugate
  let eU : (Fin g → ℤ) ≃ (Fin g → ℤ) :=
    { toFun := fun m => U *ᵥ m
      invFun := fun n => Uinv *ᵥ n
      left_inv := fun m => by dsimp only; rw [Matrix.mulVec_mulVec, hUl, Matrix.one_mulVec]
      right_inv := fun n => by dsimp only; rw [Matrix.mulVec_mulVec, hUr, Matrix.one_mulVec] }
  unfold riemannTheta
  symm
  rw [← eU.tsum_eq]
  refine tsum_congr fun m => ?_
  dsimp [eU, riemannThetaTerm]
  congr 1
  simp only [add_zero]
  let mc : Fin g → ℂ := fun j => ((m j : ℝ) : ℂ)
  have hUmc : (fun j : Fin g => (((U *ᵥ m) j : ℝ) : ℂ)) = UC *ᵥ mc := by
    ext j
    simp [UC, mc, Matrix.mulVec, dotProduct]
  change Complex.I * Real.pi * ((fun j => (((U *ᵥ m) j : ℝ) : ℂ)) ⬝ᵥ
      (Ω.val *ᵥ fun j => (((U *ᵥ m) j : ℝ) : ℂ))) +
      2 * Real.pi * Complex.I * ((fun j => (((U *ᵥ m) j : ℝ) : ℂ)) ⬝ᵥ z) =
    Complex.I * Real.pi * (mc ⬝ᵥ ((UCᵀ * Ω.val * UC) *ᵥ mc)) +
      2 * Real.pi * Complex.I * (mc ⬝ᵥ (UCᵀ *ᵥ z))
  rw [hUmc]
  have hq : mc ⬝ᵥ ((UCᵀ * Ω.val * UC) *ᵥ mc) = (UC *ᵥ mc) ⬝ᵥ (Ω.val *ᵥ (UC *ᵥ mc)) := by
    conv_lhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hl : mc ⬝ᵥ (UCᵀ *ᵥ z) = (UC *ᵥ mc) ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [hq, hl]

/-- Conversion from Mathlib upper half-plane `ℍ` to `SiegelUpperHalfSpace 1`. -/
def toSiegel1 (τ : ℍ) : SiegelUpperHalfSpace 1 :=
  ⟨Matrix.of fun _ _ => (τ : ℂ), by
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, ?_⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i; fin_cases j; rfl)
      fun x hx => ?_
    have hx0 : x 0 ≠ 0 := by
      intro h0
      exact hx (funext fun i => by fin_cases i; exact h0)
    have him : 0 < (τ : ℂ).im := τ.2
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.map_apply,
      Matrix.of_apply]
    nlinarith [mul_self_pos.mpr hx0]⟩

@[simp]
theorem toSiegel1_val (τ : ℍ) : (toSiegel1 τ).val 0 0 = (τ : ℂ) :=
  rfl

/-- Exact bridge from `riemannTheta` at `g = 1` to Mathlib's `jacobiTheta₂`. -/
theorem riemannTheta_one_eq_jacobiTheta₂ (z : ℂ) (τ : SiegelUpperHalfSpace 1) :
    riemannTheta (0 : Fin 1 → ℝ) 0 (fun _ => z) τ = jacobiTheta₂ z (τ.val 0 0) := by
  unfold riemannTheta jacobiTheta₂
  let e1 : ℤ ≃ (Fin 1 → ℤ) :=
    ⟨fun m _ => m, fun f => f 0, fun _ => rfl, fun f => funext fun i => by fin_cases i; rfl⟩
  rw [← e1.tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp [e1, riemannThetaTerm, jacobiTheta₂_term]
  congr 1
  simp [dotProduct, Matrix.mulVec]
  ring

/-- Exact bridge from `riemannTheta` at `g = 1, z = 0` to Mathlib's `jacobiTheta`. -/
theorem riemannTheta_one_zero_eq_jacobiTheta (τ : SiegelUpperHalfSpace 1) :
    riemannTheta (0 : Fin 1 → ℝ) 0 0 τ = jacobiTheta (τ.val 0 0) := by
  convert (riemannTheta_one_eq_jacobiTheta₂ 0 τ).trans (jacobiTheta_eq_jacobiTheta₂ (τ.val 0 0)).symm

private theorem siegelNegInv_one_val (τ : SiegelUpperHalfSpace 1) :
    (siegelNegInv τ).val 0 0 = -1 / τ.val 0 0 := by
  have hunit : IsUnit τ.val.det := isUnit_iff_ne_zero.mpr (siegel_val_det_ne_zero τ)
  have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
    (Matrix.nonsing_inv_mul τ.val hunit)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
  have hτ0 : τ.val 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  rw [siegelNegInv_val, Matrix.neg_apply, neg_div, one_div]
  exact congrArg Neg.neg (eq_inv_of_mul_eq_one_left hmul)

/-- Genus-1 modular `S`-inversion functional equation for `riemannTheta` derived from Mathlib's
`jacobiTheta₂_functional_equation`. -/
theorem riemannTheta_one_S_inversion (z : ℂ) (τ : SiegelUpperHalfSpace 1) :
    riemannTheta (0 : Fin 1 → ℝ) 0 (fun _ => z) τ =
      1 / (-Complex.I * τ.val 0 0) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ.val 0 0) *
        riemannTheta (0 : Fin 1 → ℝ) 0 (fun _ => z / τ.val 0 0) (siegelNegInv τ) := by
  rw [riemannTheta_one_eq_jacobiTheta₂, riemannTheta_one_eq_jacobiTheta₂, siegelNegInv_one_val]
  exact jacobiTheta₂_functional_equation z (τ.val 0 0)

/-- Genus-`g` modular `S`-inversion for principal polarization `Ω = τ • I_g`. -/
theorem riemannTheta_principal_S_inversion (g : ℕ) (τ : SiegelUpperHalfSpace 1) :
    riemannTheta (0 : Fin g → ℝ) 0 0 (principalSiegelPoint g τ) =
      (1 / (-Complex.I * τ.val 0 0) ^ (1 / 2 : ℂ)) ^ g *
        riemannTheta (0 : Fin g → ℝ) 0 0 (siegelNegInv (principalSiegelPoint g τ)) := by
  have hneg : siegelNegInv (principalSiegelPoint g τ) = principalSiegelPoint g (siegelNegInv τ) := by
    apply Subtype.ext
    change (siegelNegInv (principalSiegelPoint g τ)).val = (principalSiegelPoint g (siegelNegInv τ)).val
    rw [siegelNegInv_val, principalSiegelPoint_val, principalSiegelPoint_val, siegelNegInv_one_val]
    have hmul :
        (-(τ.val 0 0 • (1 : Matrix (Fin g) (Fin g) ℂ))⁻¹) =
          (-1 / τ.val 0 0) • (1 : Matrix (Fin g) (Fin g) ℂ) := by
      have hτ0 : τ.val 0 0 ≠ 0 := by
        intro h0
        have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
          (Matrix.mul_nonsing_inv τ.val (isUnit_iff_ne_zero.mpr (siegel_val_det_ne_zero τ)))
        simp [Matrix.mul_apply, h0] at h
      have hinv : (τ.val 0 0 • (1 : Matrix (Fin g) (Fin g) ℂ)) *
          ((τ.val 0 0)⁻¹ • (1 : Matrix (Fin g) (Fin g) ℂ)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hτ0, one_smul, mul_one]
      have heq := Matrix.inv_eq_right_inv hinv
      rw [heq]
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.smul_apply, div_eq_mul_inv]
    exact hmul
  rw [hneg, riemannTheta_diagonal_product, riemannTheta_diagonal_product, ← mul_pow]
  congr 1
  have h1 := riemannTheta_one_S_inversion 0 τ
  change riemannTheta (0 : Fin 1 → ℝ) 0 (fun _ => 0) τ =
    1 / (-Complex.I * τ.val 0 0) ^ (1 / 2 : ℂ) *
      riemannTheta (0 : Fin 1 → ℝ) 0 (fun _ => 0) (siegelNegInv τ)
  rw [h1, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, Complex.exp_zero, mul_one]

/-- Classical Jacobi theta constant `θ₃(τ) = ∑ exp(π i n² τ) = jacobiTheta τ`. -/
def theta3 (τ : ℂ) : ℂ := jacobiTheta τ

/-- Classical Jacobi theta constant `θ₄(τ) = ∑ (-1)^n exp(π i n² τ) = jacobiTheta₂ (1/2) τ`. -/
def theta4 (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ

/-- Classical Jacobi theta constant `θ₂(τ) = ∑ exp(π i (n + 1/2)² τ)`. -/
def theta2 (τ : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * τ / 4) * jacobiTheta₂ (τ / 2) τ

theorem theta3_eq_riemannTheta (τ : SiegelUpperHalfSpace 1) :
    theta3 (τ.val 0 0) = riemannTheta (0 : Fin 1 → ℝ) 0 0 τ :=
  (riemannTheta_one_zero_eq_jacobiTheta τ).symm

theorem theta4_eq_riemannTheta (τ : SiegelUpperHalfSpace 1) :
    theta4 (τ.val 0 0) = riemannTheta (0 : Fin 1 → ℝ) (fun _ => 0) (fun _ => 1 / 2) τ := by
  unfold theta4 jacobiTheta₂ riemannTheta
  let e1 : ℤ ≃ (Fin 1 → ℤ) :=
    ⟨fun m _ => m, fun f => f 0, fun _ => rfl, fun f => funext fun i => by fin_cases i; rfl⟩
  rw [← e1.tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp [e1, jacobiTheta₂_term, riemannThetaTerm]
  congr 1
  simp [dotProduct, Matrix.mulVec]
  ring

theorem theta2_eq_riemannTheta (τ : SiegelUpperHalfSpace 1) :
    theta2 (τ.val 0 0) = riemannTheta (fun _ : Fin 1 => 1 / 2) 0 0 τ := by
  unfold theta2 jacobiTheta₂ riemannTheta
  rw [← tsum_mul_left]
  let e1 : ℤ ≃ (Fin 1 → ℤ) :=
    ⟨fun m _ => m, fun f => f 0, fun _ => rfl, fun f => funext fun i => by fin_cases i; rfl⟩
  rw [← e1.tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp [e1, jacobiTheta₂_term, riemannThetaTerm]
  rw [← Complex.exp_add]
  congr 1
  simp [dotProduct, Matrix.mulVec]
  ring

theorem theta3_one_add (τ : ℂ) : theta3 (τ + 1) = theta4 τ := by
  unfold theta3 theta4 jacobiTheta jacobiTheta₂
  refine tsum_congr fun n => ?_
  dsimp [jacobiTheta₂_term]
  have h1 : Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * (τ + 1)) =
      Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2) *
        Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * τ) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (1 / 2 : ℂ)) := by
    have hpow : Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2) = ((-1 : ℂ) ^ n) := by
      have hsq : n ^ 2 - n = 2 * (n * (n - 1) / 2) := by
        have he : 2 ∣ n * (n - 1) := (Int.even_mul_pred_self n).two_dvd
        linarith [Int.mul_ediv_cancel' he]
      have hid : Real.pi * Complex.I * (n : ℂ) ^ 2 =
          ((n * (n - 1) / 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (n : ℂ) * (Real.pi * Complex.I) := by
        have := congrArg (Int.cast (R := ℂ)) hsq
        push_cast at this
        linear_combination (Real.pi * Complex.I) * this
      rw [hid, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hpow2 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (1 / 2 : ℂ)) = ((-1 : ℂ) ^ n) := by
      have hid : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2 : ℂ) =
          (n : ℂ) * (Real.pi * Complex.I) := by ring
      rw [hid, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hpow, hpow2]
  rw [h1, h2, ← Complex.exp_add]

theorem theta4_one_add (τ : ℂ) : theta4 (τ + 1) = theta3 τ := by
  unfold theta3 theta4 jacobiTheta jacobiTheta₂
  refine tsum_congr fun n => ?_
  dsimp [jacobiTheta₂_term]
  have hid : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2 : ℂ) +
      Real.pi * Complex.I * (n : ℂ) ^ 2 * (τ + 1)) =
      ((n * (n + 1) / 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        Real.pi * Complex.I * (n : ℂ) ^ 2 * τ := by
    have he : 2 ∣ n * (n + 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> [exact ⟨k * (2 * k + 1), by ring⟩;
        exact ⟨(2 * k + 1) * (k + 1), by ring⟩]
    have hm := congrArg (Int.cast (R := ℂ)) (Int.mul_ediv_cancel' he)
    push_cast at hm
    calc
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2 : ℂ) +
          Real.pi * Complex.I * (n : ℂ) ^ 2 * (τ + 1) =
          Real.pi * Complex.I * ((n : ℂ) * ((n : ℂ) + 1)) +
            Real.pi * Complex.I * (n : ℂ) ^ 2 * τ := by ring
      _ = Real.pi * Complex.I * (2 * ((n * (n + 1) / 2 : ℤ) : ℂ)) +
            Real.pi * Complex.I * (n : ℂ) ^ 2 * τ := by rw [← hm]
      _ = ((n * (n + 1) / 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            Real.pi * Complex.I * (n : ℂ) ^ 2 * τ := by ring
  rw [hid, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem theta2_one_add_pow_eight (τ : ℂ) : theta2 (τ + 1) ^ 8 = theta2 τ ^ 8 := by
  have hstep : theta2 (τ + 1) = Complex.exp (Real.pi * Complex.I / 4) * theta2 τ := by
    unfold theta2 jacobiTheta₂
    calc
      Complex.exp (Real.pi * Complex.I * (τ + 1) / 4) * ∑' n : ℤ, jacobiTheta₂_term n ((τ + 1) / 2) (τ + 1) =
          ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (τ + 1) / 4) *
            jacobiTheta₂_term n ((τ + 1) / 2) (τ + 1) := tsum_mul_left.symm
      _ = ∑' n : ℤ, Complex.exp (Real.pi * Complex.I / 4) *
            (Complex.exp (Real.pi * Complex.I * τ / 4) * jacobiTheta₂_term n (τ / 2) τ) := by
          refine tsum_congr fun n => ?_
          dsimp [jacobiTheta₂_term]
          rw [← Complex.exp_add, ← Complex.exp_add]
          have hexp_eq :
              Real.pi * Complex.I * (τ + 1) / 4 +
                  (2 * Real.pi * Complex.I * (n : ℂ) * ((τ + 1) / 2) +
                    Real.pi * Complex.I * (n : ℂ) ^ 2 * (τ + 1)) =
                ((n * (n + 1) / 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
                  (Real.pi * Complex.I / 4 + (Real.pi * Complex.I * τ / 4 +
                    (2 * Real.pi * Complex.I * (n : ℂ) * (τ / 2) +
                      Real.pi * Complex.I * (n : ℂ) ^ 2 * τ))) := by
            have he : 2 ∣ n * (n + 1) := by
              rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> [exact ⟨k * (2 * k + 1), by ring⟩;
                exact ⟨(2 * k + 1) * (k + 1), by ring⟩]
            have hm := congrArg (Int.cast (R := ℂ)) (Int.mul_ediv_cancel' he)
            push_cast at hm
            calc
              Real.pi * Complex.I * (τ + 1) / 4 +
                  (2 * Real.pi * Complex.I * (n : ℂ) * ((τ + 1) / 2) +
                    Real.pi * Complex.I * (n : ℂ) ^ 2 * (τ + 1)) =
                  Real.pi * Complex.I * ((n : ℂ) * ((n : ℂ) + 1)) +
                    (Real.pi * Complex.I / 4 + (Real.pi * Complex.I * τ / 4 +
                      (2 * Real.pi * Complex.I * (n : ℂ) * (τ / 2) +
                        Real.pi * Complex.I * (n : ℂ) ^ 2 * τ))) := by ring
              _ = Real.pi * Complex.I * (2 * ((n * (n + 1) / 2 : ℤ) : ℂ)) +
                    (Real.pi * Complex.I / 4 + (Real.pi * Complex.I * τ / 4 +
                      (2 * Real.pi * Complex.I * (n : ℂ) * (τ / 2) +
                        Real.pi * Complex.I * (n : ℂ) ^ 2 * τ))) := by rw [← hm]
              _ = ((n * (n + 1) / 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
                    (Real.pi * Complex.I / 4 + (Real.pi * Complex.I * τ / 4 +
                      (2 * Real.pi * Complex.I * (n : ℂ) * (τ / 2) +
                        Real.pi * Complex.I * (n : ℂ) ^ 2 * τ))) := by ring
          rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, ← Complex.exp_add]
      _ = Complex.exp (Real.pi * Complex.I / 4) *
            ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * τ / 4) * jacobiTheta₂_term n (τ / 2) τ :=
          tsum_mul_left
      _ = Complex.exp (Real.pi * Complex.I / 4) *
            (Complex.exp (Real.pi * Complex.I * τ / 4) * ∑' n : ℤ, jacobiTheta₂_term n (τ / 2) τ) := by
          rw [tsum_mul_left]
  rw [hstep, mul_pow, ← Complex.exp_nat_mul,
    show (8 : ℕ) * (Real.pi * Complex.I / 4) = (1 : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

private theorem jacobiTheta₂_neg_fst (z τ : ℂ) : jacobiTheta₂ (-z) τ = jacobiTheta₂ z τ := by
  unfold jacobiTheta₂
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp [Equiv.neg, jacobiTheta₂_term]
  congr 1
  push_cast
  ring

theorem theta2_S_smul (τ : ℍ) :
    theta2 ↑(ModularGroup.S • τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) * theta4 τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (Complex.zero_im.symm ▸ ne_of_gt τ.2)
  have hfeq := jacobiTheta₂_functional_equation (1 / 2 : ℂ) (τ : ℂ)
  have hS_coe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul τ]
    simp [neg_div, one_div]
  rw [hS_coe]
  have hneg : jacobiTheta₂ ((-1 / (τ : ℂ)) / 2) (-1 / (τ : ℂ)) =
      jacobiTheta₂ ((1 / 2 : ℂ) / (τ : ℂ)) (-1 / (τ : ℂ)) := by
    rw [show (-1 / (τ : ℂ)) / 2 = -((1 / 2 : ℂ) / (τ : ℂ)) by ring]
    exact jacobiTheta₂_neg_fst _ _
  have harg : ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl <| mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτ0
  have hfeq' := congrArg (fun x => (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * x) hfeq
  have hLHS :
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          (1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-Real.pi * Complex.I * (1 / 2 : ℂ) ^ 2 / (τ : ℂ)) *
            jacobiTheta₂ ((1 / 2 : ℂ) / (τ : ℂ)) (-1 / (τ : ℂ))) =
        theta2 (-1 / (τ : ℂ)) := by
    unfold theta2
    rw [hneg]
    have hc1 : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        (1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) = 1 := mul_one_div_cancel harg
    have hc_exp : -Real.pi * Complex.I * (1 / 2 : ℂ) ^ 2 / (τ : ℂ) =
        Real.pi * Complex.I * (-1 / (τ : ℂ)) / 4 := by ring
    rw [hc_exp, ← mul_assoc, ← mul_assoc, hc1, one_mul]
  exact hLHS.symm.trans hfeq'.symm

theorem theta4_S_smul (τ : ℍ) :
    theta4 ↑(ModularGroup.S • τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) * theta2 τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (Complex.zero_im.symm ▸ ne_of_gt τ.2)
  have hS_sq : ModularGroup.S • (ModularGroup.S • τ) = τ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.modular_S_smul]
    simp
  have h2 := theta2_S_smul (ModularGroup.S • τ)
  rw [hS_sq] at h2
  have hre : 0 < (-Complex.I * (τ : ℂ)).re := by
    simpa [Complex.mul_re] using τ.2
  have hnotpi : (-Complex.I * (τ : ℂ)).arg ≠ Real.pi := by
    intro hpi
    have hneg := Complex.arg_eq_pi_iff.mp hpi
    linarith [hre, hneg.1]
  have hinv_eq : (-Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ)) = (-Complex.I * (τ : ℂ))⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    field_simp [hτ0, Complex.I_ne_zero]
    rw [Complex.I_sq]
  rw [hinv_eq, Complex.inv_cpow _ _ hnotpi] at h2
  have hpow_ne : ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl <| mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτ0
  have hmul := congrArg (fun x => (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * x) h2
  rw [← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul] at hmul
  exact hmul.symm

private theorem riemannTheta_one_half_half_eq_zero (τ : SiegelUpperHalfSpace 1) :
    riemannTheta (fun _ : Fin 1 => 1 / 2) 0 (fun _ => 1 / 2) τ = 0 := by
  unfold riemannTheta
  let f : (Fin 1 → ℤ) → ℂ := riemannThetaTerm (fun _ : Fin 1 => 1 / 2) 0 (fun _ => 1 / 2) τ
  let eNeg : (Fin 1 → ℤ) ≃ (Fin 1 → ℤ) :=
    ⟨fun n i => -n i - 1, fun n i => -n i - 1,
      fun n => funext fun i => by ring, fun n => funext fun i => by ring⟩
  have hneg : ∀ n : Fin 1 → ℤ, f (eNeg n) = -f n := by
    intro n
    dsimp [f, eNeg, riemannThetaTerm]
    have hq :
        ((fun j => ((((-n j - 1 : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ
            (τ.val *ᵥ fun j => ((((-n j - 1 : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ))) =
          ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ
            (τ.val *ᵥ fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ))) := by
      simp [dotProduct, Matrix.mulVec]
      ring
    have hl :
        (2 * Real.pi * Complex.I *
            ((fun j => ((((-n j - 1 : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ))) =
          -(2 * Real.pi * Complex.I *
            ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ))) := by
      simp [dotProduct]
      ring
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I *
            ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ))) =
          -Complex.exp (-(2 * Real.pi * Complex.I *
            ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ)))) := by
      have hdiff :
          Complex.exp (-(2 * Real.pi * Complex.I *
              ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ)))) =
            ((-1 : ℂ) ^ (-n 0) * (-Complex.I)) := by
        have hid : -(2 * Real.pi * Complex.I *
            ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ))) =
            ((-n 0 : ℤ) : ℂ) * (Real.pi * Complex.I) + -(Real.pi / 2 * Complex.I) := by
          simp [dotProduct]
          ring
        rw [hid, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
          Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      have hsame :
          Complex.exp (2 * Real.pi * Complex.I *
              ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ))) =
            ((-1 : ℂ) ^ (n 0) * Complex.I) := by
        have hid : 2 * Real.pi * Complex.I *
            ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ)) =
            ((n 0 : ℤ) : ℂ) * (Real.pi * Complex.I) + (Real.pi / 2) * Complex.I := by
          simp [dotProduct]
          ring
        rw [hid, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
          Complex.exp_pi_div_two_mul_I]
      have hzpow : ((-1 : ℂ) ^ (-n 0)) = ((-1 : ℂ) ^ (n 0)) := by
        rw [_root_.zpow_neg]
        refine inv_eq_of_mul_eq_one_left ?_
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
          show n 0 + n 0 = 2 * n 0 by ring, _root_.zpow_mul]
        norm_num
      rw [hdiff, hsame, hzpow]
      ring
    simp only [add_zero] at hq hl hexp ⊢
    rw [Complex.exp_add, Complex.exp_add, hq, hl]
    calc
      Complex.exp (Complex.I * Real.pi * ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ
          (τ.val *ᵥ fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)))) *
          Complex.exp (-(2 * Real.pi * Complex.I *
            ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ)))) =
          Complex.exp (Complex.I * Real.pi * ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ
            (τ.val *ᵥ fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)))) *
            (-Complex.exp (2 * Real.pi * Complex.I *
              ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ)))) := by
        rw [hexp]; ring
      _ = -(Complex.exp (Complex.I * Real.pi * ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ
            (τ.val *ᵥ fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)))) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((fun j => (((n j : ℝ) + 1 / 2 : ℝ) : ℂ)) ⬝ᵥ fun _ => (1 / 2 : ℂ)))) := by ring
  have heq : (∑' n, f n) = -∑' n, f n := by
    calc
      (∑' n, f n) = ∑' n, f (eNeg n) := (eNeg.tsum_eq f).symm
      _ = ∑' n, (-f n) := tsum_congr hneg
      _ = -∑' n, f n := tsum_neg
  have h2 : (2 : ℂ) * ∑' n, f n = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem sum_fin1_bool (g : (Fin 1 → Bool) → ℂ) :
    (∑ δ : Fin 1 → Bool, g δ) = g (fun _ => false) + g (fun _ => true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    ⟨fun b _ => b, fun f => f 0, fun _ => rfl, fun f => funext fun i => by fin_cases i; rfl⟩
  rw [← e.sum_comp]
  simp [e, add_comm]

/-- First Landen doubling identity: `θ₃(τ)² = θ₃(2τ)² + θ₂(2τ)²`. -/
theorem theta3_sq_eq_theta3_two_sq_add_theta2_two_sq (τ : SiegelUpperHalfSpace 1) :
    theta3 (τ.val 0 0) ^ 2 =
      theta3 ((twoMulSiegel τ).val 0 0) ^ 2 + theta2 ((twoMulSiegel τ).val 0 0) ^ 2 := by
  have hadd := riemannTheta_mul_eq_sum_halfChar (0 : Fin 1 → ℂ) 0 τ
  rw [sum_fin1_bool] at hadd
  have hfalse : halfChar (fun _ : Fin 1 => false) = 0 := by ext i; rfl
  have htrue : halfChar (fun _ : Fin 1 => true) = fun _ => 1 / 2 := by ext i; rfl
  simp only [add_zero, sub_zero, hfalse, htrue] at hadd
  rw [← theta3_eq_riemannTheta τ, ← theta3_eq_riemannTheta (twoMulSiegel τ),
    ← theta2_eq_riemannTheta (twoMulSiegel τ), ← sq, ← sq, ← sq] at hadd
  exact hadd

/-- Second Landen doubling identity: `θ₄(τ)² = θ₃(2τ)² - θ₂(2τ)²`. -/
theorem theta4_sq_eq_theta3_two_sq_sub_theta2_two_sq (τ : SiegelUpperHalfSpace 1) :
    theta4 (τ.val 0 0) ^ 2 =
      theta3 ((twoMulSiegel τ).val 0 0) ^ 2 - theta2 ((twoMulSiegel τ).val 0 0) ^ 2 := by
  have hadd := riemannTheta_mul_eq_sum_halfChar (fun _ : Fin 1 => (1 / 2 : ℂ)) (fun _ => 1 / 2) τ
  rw [sum_fin1_bool] at hadd
  have hfalse : halfChar (fun _ : Fin 1 => false) = 0 := by ext i; rfl
  have htrue : halfChar (fun _ : Fin 1 => true) = fun _ => 1 / 2 := by ext i; rfl
  have hsum_z : (fun _ : Fin 1 => (1 / 2 : ℂ)) + (fun _ => 1 / 2) =
      fun j => (((![1] : Fin 1 → ℤ) j : ℝ) : ℂ) := by
    ext i; fin_cases i; norm_num
  have hsub_z : (fun _ : Fin 1 => (1 / 2 : ℂ)) - (fun _ => 1 / 2) = 0 := by ext i; norm_num
  simp only [hfalse, htrue, hsum_z, hsub_z] at hadd
  have h01 := riemannTheta_add_int (0 : Fin 1 → ℝ) 0 (0 : Fin 1 → ℂ) (twoMulSiegel τ) ![1]
  have h11 := riemannTheta_add_int (fun _ : Fin 1 => 1 / 2) 0 (0 : Fin 1 → ℂ) (twoMulSiegel τ) ![1]
  simp only [zero_add, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
    Fin.sum_univ_one, Matrix.cons_val_zero] at h01 h11
  rw [mul_zero, Complex.exp_zero, one_mul] at h01
  have harg11 : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) * ((1 : ℤ) : ℝ) : ℝ) : ℂ) =
      Real.pi * Complex.I := by
    push_cast; ring
  rw [harg11, Complex.exp_pi_mul_I] at h11
  rw [h01, h11] at hadd
  have hth4 : riemannTheta (0 : Fin 1 → ℝ) 0 (fun _ : Fin 1 => (1 / 2 : ℂ)) τ = theta4 (τ.val 0 0) := by
    convert (theta4_eq_riemannTheta τ).symm
  rw [hth4, ← theta3_eq_riemannTheta (twoMulSiegel τ), ← theta2_eq_riemannTheta (twoMulSiegel τ),
    ← sq] at hadd
  linear_combination hadd

/-- Third Landen doubling identity: `θ₃(τ) * θ₄(τ) = θ₄(2τ)²`. -/
theorem theta3_mul_theta4_eq_theta4_two_sq (τ : SiegelUpperHalfSpace 1) :
    theta3 (τ.val 0 0) * theta4 (τ.val 0 0) = theta4 ((twoMulSiegel τ).val 0 0) ^ 2 := by
  have hadd := riemannTheta_mul_eq_sum_halfChar (0 : Fin 1 → ℂ) (fun _ => 1 / 2) τ
  rw [sum_fin1_bool] at hadd
  have hfalse : halfChar (fun _ : Fin 1 => false) = 0 := by ext i; rfl
  have htrue : halfChar (fun _ : Fin 1 => true) = fun _ => 1 / 2 := by ext i; rfl
  simp only [hfalse, htrue, zero_add, zero_sub] at hadd
  have hhalf_zero : riemannTheta (fun _ : Fin 1 => 1 / 2) 0 (fun _ : Fin 1 => (1 / 2 : ℂ))
      (twoMulSiegel τ) = 0 := riemannTheta_one_half_half_eq_zero (twoMulSiegel τ)
  have hneg_half : riemannTheta (0 : Fin 1 → ℝ) 0 (-fun _ : Fin 1 => (1 / 2 : ℂ)) (twoMulSiegel τ) =
      riemannTheta (0 : Fin 1 → ℝ) 0 (fun _ => 1 / 2) (twoMulSiegel τ) :=
    riemannTheta_zero_char_even _ (twoMulSiegel τ)
  have hth4_1 : riemannTheta (0 : Fin 1 → ℝ) 0 (fun _ : Fin 1 => (1 / 2 : ℂ)) τ = theta4 (τ.val 0 0) := by
    convert (theta4_eq_riemannTheta τ).symm
  have hth4_2 : riemannTheta (0 : Fin 1 → ℝ) 0 (fun _ : Fin 1 => (1 / 2 : ℂ)) (twoMulSiegel τ) =
      theta4 ((twoMulSiegel τ).val 0 0) := by
    convert (theta4_eq_riemannTheta (twoMulSiegel τ)).symm
  rw [hhalf_zero, zero_mul, add_zero, hneg_half, hth4_1, hth4_2,
    ← theta3_eq_riemannTheta τ, ← sq] at hadd
  exact hadd

/-- Fourth Landen doubling identity: `θ₂(τ)² = 2 * θ₂(2τ) * θ₃(2τ)`. -/
theorem theta2_sq_eq_two_mul_theta2_two_mul_theta3_two (τ : SiegelUpperHalfSpace 1) :
    theta2 (τ.val 0 0) ^ 2 =
      2 * theta2 ((twoMulSiegel τ).val 0 0) * theta3 ((twoMulSiegel τ).val 0 0) := by
  let zτ : Fin 1 → ℂ := fun _ => τ.val 0 0 / 2
  have hadd := riemannTheta_mul_eq_sum_halfChar zτ zτ τ
  rw [sum_fin1_bool] at hadd
  have hfalse : halfChar (fun _ : Fin 1 => false) = 0 := by ext i; rfl
  have htrue : halfChar (fun _ : Fin 1 => true) = fun _ => 1 / 2 := by ext i; rfl
  simp only [hfalse, htrue, sub_self] at hadd
  have hshiftL : theta2 (τ.val 0 0) =
      Complex.exp (Complex.I * Real.pi * (τ.val 0 0 / 4)) * riemannTheta (0 : Fin 1 → ℝ) 0 zτ τ := by
    rw [theta2_eq_riemannTheta τ, riemannTheta_shift_char]
    dsimp only
    refine congrArg₂ (fun a b => Complex.exp a * riemannTheta (0 : Fin 1 → ℝ) 0 b τ) ?_ ?_
    · simp [dotProduct, Matrix.mulVec]
      ring
    · ext i; fin_cases i; simp [zτ, Matrix.mulVec, dotProduct]; ring
  have hshiftR1 : theta2 ((twoMulSiegel τ).val 0 0) =
      Complex.exp (Complex.I * Real.pi * (τ.val 0 0 / 2)) *
        riemannTheta (0 : Fin 1 → ℝ) 0 (zτ + zτ) (twoMulSiegel τ) := by
    rw [theta2_eq_riemannTheta (twoMulSiegel τ), riemannTheta_shift_char]
    dsimp only
    refine congrArg₂
      (fun a b => Complex.exp a * riemannTheta (0 : Fin 1 → ℝ) 0 b (twoMulSiegel τ)) ?_ ?_
    · simp [twoMulSiegel_val, dotProduct, Matrix.mulVec]
      ring
    · ext i; fin_cases i; simp [zτ, twoMulSiegel_val, Matrix.mulVec, dotProduct]; ring
  have hshiftR2 : riemannTheta (fun _ : Fin 1 => 1 / 2) 0 (zτ + zτ) (twoMulSiegel τ) =
      Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 2)) * theta3 ((twoMulSiegel τ).val 0 0) := by
    have h1 := riemannTheta_shift_char (fun _ : Fin 1 => 1 / 2) 0 (zτ + zτ) (twoMulSiegel τ)
    dsimp only at h1
    have hom := riemannTheta_add_omega_int (0 : Fin 1 → ℝ) 0 (0 : Fin 1 → ℂ) (twoMulSiegel τ) ![1]
    dsimp only at hom
    have hone_vec : (fun j : Fin 1 => (((![1] : Fin 1 → ℤ) j : ℝ) : ℂ)) = (1 : Fin 1 → ℂ) := by
      ext i; fin_cases i; simp
    have hom_q : ((1 : Fin 1 → ℂ) ⬝ᵥ ((twoMulSiegel τ).val *ᵥ (1 : Fin 1 → ℂ))) = 2 * τ.val 0 0 := by
      simp [twoMulSiegel_val, dotProduct, Matrix.mulVec]
    rw [hone_vec] at hom
    rw [hom_q] at hom
    have hz0 : (fun _ : Fin 1 => (0 : ℂ)) = 0 := rfl
    simp only [Pi.zero_apply, Complex.ofReal_zero, add_zero, zero_add] at hom
    rw [hz0, dotProduct_zero, mul_zero, sub_zero] at hom
    rw [h1]
    have h1z : zτ + zτ + (twoMulSiegel τ).val *ᵥ (fun _ => ((1 / 2 : ℝ) : ℂ)) +
        (fun j => ((0 : Fin 1 → ℝ) j : ℂ)) = (twoMulSiegel τ).val *ᵥ (1 : Fin 1 → ℂ) := by
      ext i; fin_cases i; simp [zτ, twoMulSiegel_val, Matrix.mulVec, dotProduct]; ring
    rw [h1z, hom, ← theta3_eq_riemannTheta (twoMulSiegel τ), ← mul_assoc, ← Complex.exp_add]
    refine congrArg (· * theta3 ((twoMulSiegel τ).val 0 0)) (congrArg Complex.exp ?_)
    simp [zτ, twoMulSiegel_val, dotProduct, Matrix.mulVec]
    ring
  rw [← theta2_eq_riemannTheta (twoMulSiegel τ), ← theta3_eq_riemannTheta (twoMulSiegel τ)] at hadd
  have heL : (riemannTheta (0 : Fin 1 → ℝ) 0 zτ τ) * (riemannTheta (0 : Fin 1 → ℝ) 0 zτ τ) =
      Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 2)) * (theta2 (τ.val 0 0)) ^ 2 := by
    have hinv : riemannTheta (0 : Fin 1 → ℝ) 0 zτ τ =
        Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 4)) * theta2 (τ.val 0 0) := by
      rw [hshiftL, ← mul_assoc, ← Complex.exp_add]
      have h0 : -Complex.I * Real.pi * (τ.val 0 0 / 4) + Complex.I * Real.pi * (τ.val 0 0 / 4) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    rw [hinv]
    calc
      (Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 4)) * theta2 (τ.val 0 0)) *
          (Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 4)) * theta2 (τ.val 0 0)) =
          (Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 4)) *
            Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 4))) * (theta2 (τ.val 0 0)) ^ 2 := by ring
      _ = Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 2)) * (theta2 (τ.val 0 0)) ^ 2 := by
        rw [← Complex.exp_add]; congr 2; ring
  have heR1 : riemannTheta (0 : Fin 1 → ℝ) 0 (zτ + zτ) (twoMulSiegel τ) =
      Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 2)) * theta2 ((twoMulSiegel τ).val 0 0) := by
    rw [hshiftR1, ← mul_assoc, ← Complex.exp_add]
    have h0 : -Complex.I * Real.pi * (τ.val 0 0 / 2) + Complex.I * Real.pi * (τ.val 0 0 / 2) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [heL, heR1, hshiftR2] at hadd
  have hexp_ne : Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hmul : Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 2)) * (theta2 (τ.val 0 0)) ^ 2 =
      Complex.exp (-Complex.I * Real.pi * (τ.val 0 0 / 2)) *
        (2 * theta2 ((twoMulSiegel τ).val 0 0) * theta3 ((twoMulSiegel τ).val 0 0)) := by
    linear_combination hadd
  exact mul_left_cancel₀ hexp_ne hmul

/-- **Jacobi Quartic Identity (`θ₃⁴ = θ₄⁴ + θ₂⁴`):** derived algebraically from the Landen
doubling laws of `riemannTheta_mul_eq_sum_halfChar`. -/
theorem jacobi_quartic_identity (τ : SiegelUpperHalfSpace 1) :
    theta3 (τ.val 0 0) ^ 4 = theta4 (τ.val 0 0) ^ 4 + theta2 (τ.val 0 0) ^ 4 := by
  have h1 := theta3_sq_eq_theta3_two_sq_add_theta2_two_sq τ
  have h2 := theta4_sq_eq_theta3_two_sq_sub_theta2_two_sq τ
  have h4 := theta2_sq_eq_two_mul_theta2_two_mul_theta3_two τ
  linear_combination
    (theta3 (τ.val 0 0) ^ 2 + theta3 ((twoMulSiegel τ).val 0 0) ^ 2 +
        theta2 ((twoMulSiegel τ).val 0 0) ^ 2) * h1 -
      (theta4 (τ.val 0 0) ^ 2 + theta3 ((twoMulSiegel τ).val 0 0) ^ 2 -
        theta2 ((twoMulSiegel τ).val 0 0) ^ 2) * h2 -
      (theta2 (τ.val 0 0) ^ 2 + 2 * theta2 ((twoMulSiegel τ).val 0 0) *
        theta3 ((twoMulSiegel τ).val 0 0)) * h4

end ModularTransformations

section JacobianTorusAndAutomorphy

/-- Explicit `ℝ`-linear isomorphism `(Fin g ⊕ Fin g → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)` mapping
`(u, v) ↦ u + Ω *ᵥ v`, with explicit inverse `(Re z - (Re Ω)(Im Ω)⁻¹(Im z), (Im Ω)⁻¹(Im z))`. -/
def siegelRealEquiv {g : ℕ} (Ω : SiegelUpperHalfSpace g) :
    (Fin g ⊕ Fin g → ℝ) ≃ₗ[ℝ] (Fin g → ℂ) where
  toFun f := fun k =>
    (f (Sum.inl k) : ℂ) + (Ω.val *ᵥ fun j => (f (Sum.inr j) : ℂ)) k
  invFun z :=
    let M : Matrix (Fin g) (Fin g) ℝ := Ω.val.map Complex.im
    let vr : Fin g → ℝ := M⁻¹ *ᵥ fun k => (z k).im
    let ur : Fin g → ℝ := (fun k => (z k).re) - (Ω.val.map Complex.re) *ᵥ vr
    Sum.elim ur vr
  left_inv f := by
    let M : Matrix (Fin g) (Fin g) ℝ := Ω.val.map Complex.im
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr Ω.imPosDef.det_pos.ne'
    have hIm : (fun k => ((f (Sum.inl k) : ℂ) +
        (Ω.val *ᵥ fun j => (f (Sum.inr j) : ℂ)) k).im) = M *ᵥ fun j => f (Sum.inr j) := by
      ext k
      simp [M, Matrix.mulVec, dotProduct, Complex.mul_im]
    have hRe : (fun k => ((f (Sum.inl k) : ℂ) +
        (Ω.val *ᵥ fun j => (f (Sum.inr j) : ℂ)) k).re) =
        (fun k => f (Sum.inl k)) + (Ω.val.map Complex.re) *ᵥ fun j => f (Sum.inr j) := by
      ext k
      simp [Matrix.mulVec, dotProduct, Complex.mul_re]
    have hv : M⁻¹ *ᵥ (M *ᵥ fun j => f (Sum.inr j)) = fun j => f (Sum.inr j) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    ext x
    cases x with
    | inl k =>
      dsimp only
      rw [hIm, hv, hRe]
      simp
    | inr j =>
      dsimp only
      rw [hIm, hv]
      rfl
  right_inv z := by
    let M : Matrix (Fin g) (Fin g) ℝ := Ω.val.map Complex.im
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr Ω.imPosDef.det_pos.ne'
    let vr : Fin g → ℝ := M⁻¹ *ᵥ fun k => (z k).im
    have hMvr : M *ᵥ vr = fun k => (z k).im := by
      dsimp [vr]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    ext k
    · apply Complex.ext
      · change ((z k).re - ((Ω.val.map Complex.re) *ᵥ vr) k) +
            ((Ω.val *ᵥ fun j => (vr j : ℂ)) k).re = (z k).re
        have hdot : ((Ω.val *ᵥ fun j => (vr j : ℂ)) k).re = ((Ω.val.map Complex.re) *ᵥ vr) k := by
          simp [Matrix.mulVec, dotProduct, Complex.mul_re]
        rw [hdot]
        ring
      · change 0 + ((Ω.val *ᵥ fun j => (vr j : ℂ)) k).im = (z k).im
        have hdot : ((Ω.val *ᵥ fun j => (vr j : ℂ)) k).im = (M *ᵥ vr) k := by
          simp [M, Matrix.mulVec, dotProduct, Complex.mul_im]
        rw [zero_add, hdot, hMvr]
  map_add' f₁ f₂ := by
    ext k
    simp only [Pi.add_apply, Complex.ofReal_add, Matrix.mulVec, dotProduct, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Matrix.mulVec, dotProduct, Complex.real_smul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Real basis of `ℂ^g` spanning the period lattice `ℤ^g + Ω ℤ^g`. -/
def siegelPeriodBasis {g : ℕ} (Ω : SiegelUpperHalfSpace g) :
    Module.Basis (Fin g ⊕ Fin g) ℝ (Fin g → ℂ) :=
  (Pi.basisFun ℝ (Fin g ⊕ Fin g)).map (siegelRealEquiv Ω)

/-- Period lattice `Λ_Ω = ℤ^g + Ω ℤ^g ⊂ ℂ^g` as a `ℤ`-submodule. -/
def siegelPeriodLattice {g : ℕ} (Ω : SiegelUpperHalfSpace g) : Submodule ℤ (Fin g → ℂ) :=
  Submodule.span ℤ (Set.range (siegelPeriodBasis Ω))

instance instDiscreteSiegelPeriodLattice {g : ℕ} (Ω : SiegelUpperHalfSpace g) :
    DiscreteTopology (siegelPeriodLattice Ω) := by
  unfold siegelPeriodLattice
  infer_instance

instance instIsZLatticeSiegelPeriodLattice {g : ℕ} (Ω : SiegelUpperHalfSpace g) :
    IsZLattice ℝ (siegelPeriodLattice Ω) := by
  unfold siegelPeriodLattice
  infer_instance

/-- Exact membership characterization `z ∈ Λ_Ω ↔ ∃ m n : Fin g → ℤ, z = m + Ω n`. -/
theorem mem_siegelPeriodLattice_iff {g : ℕ} (Ω : SiegelUpperHalfSpace g) (z : Fin g → ℂ) :
    z ∈ siegelPeriodLattice Ω ↔
      ∃ m n : Fin g → ℤ, z = (fun j => (m j : ℂ)) + Ω.val *ᵥ (fun j => (n j : ℂ)) := by
  unfold siegelPeriodLattice siegelPeriodBasis
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun j => c (Sum.inl j), fun j => c (Sum.inr j), ?_⟩
    rw [← hc]
    have hsum :
        (∑ i : Fin g ⊕ Fin g, c i • ((Pi.basisFun ℝ (Fin g ⊕ Fin g)).map (siegelRealEquiv Ω)) i) =
          siegelRealEquiv Ω (fun i => (c i : ℝ)) := by
      simp only [Module.Basis.map_apply]
      simp_rw [← map_zsmul, ← map_sum]
      congr 1
      ext x
      rw [Finset.sum_apply, Finset.sum_eq_single x
        (fun b _ hb => by simp [Pi.basisFun_apply, hb]) (by simp)]
      simp [Pi.basisFun_apply, Pi.smul_apply, zsmul_eq_mul]
    rw [hsum]
    ext k
    simp [siegelRealEquiv]
  · rintro ⟨m, n, rfl⟩
    refine ⟨Sum.elim m n, ?_⟩
    have hsum :
        (∑ i : Fin g ⊕ Fin g,
            Sum.elim m n i • ((Pi.basisFun ℝ (Fin g ⊕ Fin g)).map (siegelRealEquiv Ω)) i) =
          siegelRealEquiv Ω (fun i => ((Sum.elim m n : Fin g ⊕ Fin g → ℤ) i : ℝ)) := by
      simp only [Module.Basis.map_apply]
      simp_rw [← map_zsmul, ← map_sum]
      congr 1
      ext x
      rw [Finset.sum_apply, Finset.sum_eq_single x
        (fun b _ hb => by simp [Pi.basisFun_apply, hb]) (by simp)]
      simp [Pi.basisFun_apply, Pi.smul_apply, zsmul_eq_mul]
    rw [hsum]
    ext k
    simp [siegelRealEquiv]

/-- Compact connected Hausdorff complex Jacobian torus `ℂ^g ⧸ (ℤ^g + Ω ℤ^g)`, reusing
`InfoGeometry.GrandUnification.ComplexTorus`. -/
abbrev JacobianTorus {g : ℕ} (Ω : SiegelUpperHalfSpace g) : Type :=
  InfoGeometry.GrandUnification.ComplexTorus (Fin g → ℂ) (siegelPeriodLattice Ω)

/-- Combined theta automorphy cocycle under arbitrary period lattice shifts `m + Ω n ∈ Λ_Ω`. -/
theorem riemannTheta_jacobian_cocycle {g : ℕ} (α β : Fin g → ℝ) (z : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) (m n : Fin g → ℤ) :
    let mv : Fin g → ℂ := fun j => (m j : ℂ)
    let nv : Fin g → ℂ := fun j => (n j : ℂ)
    riemannTheta α β (z + (mv + Ω.val *ᵥ nv)) Ω =
      Complex.exp (-Complex.I * Real.pi * (nv ⬝ᵥ (Ω.val *ᵥ nv)) -
          2 * Real.pi * Complex.I * (nv ⬝ᵥ fun j => z j + (β j : ℂ)) +
          2 * Real.pi * Complex.I * ∑ j : Fin g, ((α j * (m j : ℝ) : ℝ) : ℂ)) *
        riemannTheta α β z Ω := by
  intro mv nv
  have hnv : nv = fun j => ((n j : ℝ) : ℂ) := by ext j; simp [nv]
  have hplus : z + (mv + Ω.val *ᵥ nv) =
      (z + Ω.val *ᵥ fun j => ((n j : ℝ) : ℂ)) + fun j => ((m j : ℝ) : ℂ) := by
    ext j; simp [mv, hnv]; ring
  rw [hplus, riemannTheta_add_int, riemannTheta_add_omega_int, ← mul_assoc, ← Complex.exp_add, hnv]
  congr 2
  ring

end JacobianTorusAndAutomorphy

end InfoGeometry.GrandUnification.SiegelModularAndAddition

