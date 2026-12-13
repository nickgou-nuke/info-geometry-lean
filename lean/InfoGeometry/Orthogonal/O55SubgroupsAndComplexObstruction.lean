/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.UnitaryGroup
import InfoGeometry.Canonical.Orthogonal55FourComponents
import InfoGeometry.Canonical.OrthogonalGroup55
import InfoGeometry.Canonical.Cl55WittWeylReflections
import InfoGeometry.Clifford.O55SymmetricBlockGrading
import InfoGeometry.Clifford.Cl55ParaKahlerMetric
import InfoGeometry.Algebra.AnyonFiniteSpinBraid.AnyonTypeDParameterCount
import InfoGeometry.Algebra.AnyonFiniteSpinBraid.AnyonCoxeterQuotient
import InfoGeometry.Orthogonal.O55CartanClassification
import InfoGeometry.Orthogonal.O55CartanCharPoly
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras

/-!
# Symmetry Subgroups, Complex-Structure Obstruction, and Weyl Groups of `O(5, 5)`

This module formalizes three structural pillars for the split `(5, 5)` orthogonal group:
1. **Complex-structure obstruction (R3.c1)**: An inductive `2`-plane `span{u, J u}`
   orthogonal-complement parity-of-signature argument shows that any finite-dimensional
   real nondegenerate symmetric bilinear form admitting an orthogonal complex structure
   `J^2 = -I` has even positive signature `sigPos`. Since `splitBilin` on `SplitIndex → ℝ`
   has `sigPos = 5`, no orthogonal complex structure exists in `O(5, 5)`.
2. **Symmetry subgroups of `O(5, 5)` (R3.c2)**:
   - Maximal compact `K = O(5) × O(5)` (`K_O5xO5`) and identity-component maximal compact
     `K_SO5xSO5 = SO(5) × SO(5) = K_O5xO5 ⊓ SO_0(5, 5)`.
   - The `GL(5, ℝ)` para-Kähler Levi subgroup `GL5_paraKahler_Levi` (`g ↦ diag(g, (g⁻¹)ᵀ)`
     in the Witt frame), preserving `wittVPlus`, `wittVMinus`, `paraKahlerK`, and
     `Cl55ParaKahlerMetric.diagonalOmega`, with `gl5ParaKahlerLeviHom g ∈ SO_0(5, 5) ↔ 0 < det g`.
   - General block-orthogonal subgroups `O(p, q) × O(5 - p, 5 - q) ≤ O(5, 5)` and the
     explicit relativistic product `O(2, 4) × O(1, 3)` (both canonical and aligned with
     `O55RelativisticSubalgebras.S24` / `S31`).
3. **Weyl groups `W(D_5)` and `W(B_5)` (R3.c3)**:
   Via the odd-rank determinant-fixing cocycle `s = sign(σ)` multiplying both `5 × 5` blocks,
   `W_B5` (`card = 3840`) embeds into `K_O5xO5 ≤ O(5, 5)` and `W_D5 = W_B5 ⊓ SO_0(5, 5)`
   (`card = 1920`, index `2`) embeds into `K_SO5xSO5 ≤ SO_0(5, 5)`, bridged to
   `Cl55WittLieRouting`, `AnyonTypeDParameterCount`, `AnyonCoxeterQuotient`, and
   `O55CartanClassification` / `O55CartanCharPoly`.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction

open Matrix
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Clifford.ParaKahler55SUSYClosure
open InfoGeometry.Clifford.Cl55ParaKahlerMetric
open InfoGeometry.Canonical.O55Representation
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Canonical.Cl55WittLieRouting
open InfoGeometry.Algebra.AnyonFiniteSpinBraid
open InfoGeometry.Orthogonal.O55CartanClassification
open InfoGeometry.Orthogonal.O55CartanCharPoly

private def rangeMulEquiv {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : G ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

/-! ## Part 1 (R3.c1): Complex-Structure Obstruction in `O(5, 5)` -/

/-- The `(5, 5)` split bilinear form on `SplitIndex → ℝ` induced by `splitMetric`. -/
def splitBilin : LinearMap.BilinForm ℝ (SplitIndex → ℝ) :=
  Matrix.toBilin' splitMetric

theorem splitBilin_apply (u v : SplitIndex → ℝ) :
    splitBilin u v = u ⬝ᵥ (splitMetric *ᵥ v) := by
  simp [splitBilin, Matrix.toBilin'_apply']

theorem splitBilin_symm : splitBilin.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro u v
  rw [splitBilin_apply, splitBilin_apply, dotProduct_comm]
  have hT : splitMetricᵀ = splitMetric := by
    rw [splitMetric, Matrix.fromBlocks_transpose]
    simp
  conv_lhs => rw [← hT]
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

theorem splitBilin_nondegenerate : splitBilin.Nondegenerate := by
  have hL : ∀ u : SplitIndex → ℝ, (∀ v : SplitIndex → ℝ, splitBilin u v = 0) → u = 0 := by
    intro u hu
    ext s
    have h1 : splitBilin u (splitMetric *ᵥ Pi.single s (1 : ℝ)) = 0 :=
      hu (splitMetric *ᵥ Pi.single s (1 : ℝ))
    rw [splitBilin_apply, Matrix.mulVec_mulVec, splitMetric_sq, Matrix.one_mulVec,
      dotProduct_single, mul_one] at h1
    exact h1
  refine ⟨hL, fun v hv => hL v (fun u => ?_)⟩
  rw [(LinearMap.BilinForm.isSymm_def.mp splitBilin_symm) v u]
  exact hv u

private theorem exists_anisotropic_of_nondegenerate
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V]
    (B : LinearMap.BilinForm ℝ V) (hSymm : B.IsSymm) (hND : B.Nondegenerate) :
    ∃ u : V, B u u ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  apply hu
  apply hND.1
  intro v
  have hpol : B (u + v) (u + v) = B u u + 2 * B u v + B v v := by
    have hvu : B v u = B u v := (LinearMap.BilinForm.isSymm_def.mp hSymm) v u
    simp only [map_add, LinearMap.add_apply, hvu]
    ring
  rw [h (u + v), h u, h v, zero_add, add_zero] at hpol
  exact (mul_eq_zero.mp hpol.symm).resolve_left two_ne_zero

private theorem even_sigPos_of_orthogonal_complex_structure_aux :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n →
      ∀ (B : LinearMap.BilinForm ℝ V), B.IsSymm → B.Nondegenerate →
      ∀ (J : V →ₗ[ℝ] V), (∀ v : V, J (J v) = -v) → (∀ u v : V, B (J u) (J v) = B u v) →
      Even (sigPos (LinearMap.BilinMap.toQuadraticMap B)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hn B hSymm hND J hJ_sq hJ_iso
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hle : sigPos (LinearMap.BilinMap.toQuadraticMap B) ≤ Module.finrank ℝ V :=
        sigPos_le_finrank (LinearMap.BilinMap.toQuadraticMap B)
      rw [hn] at hle
      have h0 : sigPos (LinearMap.BilinMap.toQuadraticMap B) = 0 := Nat.eq_zero_of_le_zero hle
      rw [h0]
      exact Even.zero
    · have : Nontrivial V := Module.finrank_pos_iff.mp (hn ▸ hn_pos)
      obtain ⟨u, hu⟩ := exists_anisotropic_of_nondegenerate B hSymm hND
      have hSymm' : ∀ x y : V, B y x = B x y :=
        fun x y => (LinearMap.BilinForm.isSymm_def.mp hSymm) y x
      have hJu_sq : B (J u) (J u) = B u u := hJ_iso u u
      have hJu_orth : B u (J u) = 0 := by
        have h1 : B u (J u) = B (J u) (J (J u)) := (hJ_iso u (J u)).symm
        rw [hJ_sq, map_neg, hSymm' (J u) u] at h1
        linarith [hSymm' (J u) u]
      have hJu_orth' : B (J u) u = 0 := by rw [hSymm', hJu_orth]
      let W : Submodule ℝ V :=
        { carrier := { x : V | B u x = 0 ∧ B (J u) x = 0 }
          zero_mem' := ⟨map_zero _, map_zero _⟩
          add_mem' := fun hx hy => ⟨by rw [map_add, hx.1, hy.1, add_zero],
            by rw [map_add, hx.2, hy.2, add_zero]⟩
          smul_mem' := fun c _ hx => ⟨by rw [map_smul, smul_eq_mul, hx.1, mul_zero],
            by rw [map_smul, smul_eq_mul, hx.2, mul_zero]⟩ }
      have hJ_W : ∀ w : W, J w.1 ∈ W := by
        intro w
        constructor
        · have h1 : B u (J w.1) = B (J u) (J (J w.1)) := (hJ_iso u (J w.1)).symm
          rw [hJ_sq, map_neg, w.2.2, neg_zero] at h1
          exact h1
        · rw [hJ_iso u w.1, w.2.1]
      let J_W : W →ₗ[ℝ] W :=
        { toFun := fun w => ⟨J w.1, hJ_W w⟩
          map_add' := fun x y => Subtype.ext (J.map_add x.1 y.1)
          map_smul' := fun c x => Subtype.ext (J.map_smul c x.1) }
      have hJ_W_sq : ∀ w : W, J_W (J_W w) = -w := fun w => Subtype.ext (hJ_sq w.1)
      let B_W : LinearMap.BilinForm ℝ W := B.restrict W
      have hB_W_iso : ∀ x y : W, B_W (J_W x) (J_W y) = B_W x y :=
        fun x y => hJ_iso x.1 y.1
      have hB_W_symm : B_W.IsSymm := by
        rw [LinearMap.BilinForm.isSymm_def]
        intro x y
        exact hSymm' y.1 x.1
      have hdecomp_mem : ∀ v : V,
          v - (B u v / B u u) • u - (B (J u) v / B u u) • J u ∈ W := by
        intro v
        constructor
        · change B u (v - (B u v / B u u) • u - (B (J u) v / B u u) • J u) = 0
          simp only [map_sub, map_smul, smul_eq_mul, hJu_orth, mul_zero, sub_zero]
          field_simp [hu]
          ring
        · change B (J u) (v - (B u v / B u u) • u - (B (J u) v / B u u) • J u) = 0
          simp only [map_sub, map_smul, smul_eq_mul, hJu_orth', hJu_sq, mul_zero, sub_zero]
          field_simp [hu]
          ring
      let decompEquiv : ((Fin 2 → ℝ) × W) ≃ₗ[ℝ] V :=
        { toFun := fun cw => cw.1 0 • u + cw.1 1 • J u + cw.2.1
          invFun := fun v =>
            (fun i => if i = 0 then B u v / B u u else B (J u) v / B u u,
              ⟨v - (B u v / B u u) • u - (B (J u) v / B u u) • J u, hdecomp_mem v⟩)
          map_add' := fun cw₁ cw₂ => by
            simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, add_smul]
            abel
          map_smul' := fun r cw => by
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
              SetLike.val_smul, RingHom.id_apply, smul_add, smul_smul]
          left_inv := fun ⟨c, w⟩ => by
            have hBu : B u (c 0 • u + c 1 • J u + w.1) / B u u = c 0 := by
              simp only [map_add, map_smul, smul_eq_mul, hJu_orth, w.2.1, mul_zero, add_zero]
              field_simp [hu]
            have hBJu : B (J u) (c 0 • u + c 1 • J u + w.1) / B u u = c 1 := by
              simp only [map_add, map_smul, smul_eq_mul, hJu_orth', hJu_sq, w.2.2,
                mul_zero, zero_add, add_zero]
              field_simp [hu]
            apply Prod.ext
            · ext i
              fin_cases i
              · simpa using hBu
              · simpa using hBJu
            · apply Subtype.ext
              change (c 0 • u + c 1 • J u + w.1) -
                  (B u (c 0 • u + c 1 • J u + w.1) / B u u) • u -
                  (B (J u) (c 0 • u + c 1 • J u + w.1) / B u u) • J u = w.1
              rw [hBu, hBJu]
              abel
          right_inv := fun v => by
            dsimp
            abel }
      have hB_W_nd_L : ∀ w : W, (∀ w' : W, B_W w w' = 0) → w = 0 := by
        intro w hw
        apply Subtype.ext
        apply hND.1 w.1
        intro v
        obtain ⟨⟨c, w'⟩, hcw⟩ := decompEquiv.surjective v
        rw [← hcw]
        change B w.1 (c 0 • u + c 1 • J u + w'.1) = 0
        have hw1 : B w.1 u = 0 := by rw [hSymm']; exact w.2.1
        have hw2 : B w.1 (J u) = 0 := by rw [hSymm']; exact w.2.2
        have hw3 : B w.1 w'.1 = 0 := hw w'
        simp only [map_add, map_smul, smul_eq_mul, hw1, hw2, hw3, mul_zero, add_zero]
      have hB_W_nd : B_W.Nondegenerate := by
        refine ⟨hB_W_nd_L, fun w hw => hB_W_nd_L w (fun w' => ?_)⟩
        rw [hB_W_symm.eq w w']
        exact hw w'
      have hfin_eq : Module.finrank ℝ ((Fin 2 → ℝ) × W) = Module.finrank ℝ V :=
        decompEquiv.finrank_eq
      rw [Module.finrank_prod, Module.finrank_fin_fun] at hfin_eq
      have hfin_W_lt : Module.finrank ℝ W < n := by omega
      have hIH : Even (sigPos (LinearMap.BilinMap.toQuadraticMap B_W)) :=
        ih (Module.finrank ℝ W) hfin_W_lt rfl B_W hB_W_symm hB_W_nd J_W hJ_W_sq hB_W_iso
      obtain ⟨w, ⟨eW⟩⟩ :=
        QuadraticForm.equivalent_weightedSumSquares (LinearMap.BilinMap.toQuadraticMap B_W)
      let weights : Fin 2 ⊕ Fin (Module.finrank ℝ W) → ℝ := Sum.elim (fun _ => B u u) w
      let eSum : ((Fin 2 → ℝ) × (Fin (Module.finrank ℝ W) → ℝ)) ≃ₗ[ℝ]
          (Fin 2 ⊕ Fin (Module.finrank ℝ W) → ℝ) :=
        { __ := (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin (Module.finrank ℝ W)) ℝ).symm
          map_add' := fun x y => by
            ext s
            rcases s with i | j <;> simp [Equiv.sumArrowEquivProdArrow]
          map_smul' := fun r x => by
            ext s
            rcases s with i | j <;> simp [Equiv.sumArrowEquivProdArrow] }
      let eProd : ((Fin 2 → ℝ) × W) ≃ₗ[ℝ] (Fin 2 ⊕ Fin (Module.finrank ℝ W) → ℝ) :=
        ((LinearEquiv.refl ℝ (Fin 2 → ℝ)).prodCongr eW.toLinearEquiv).trans eSum
      let eLin : V ≃ₗ[ℝ] (Fin 2 ⊕ Fin (Module.finrank ℝ W) → ℝ) :=
        decompEquiv.symm.trans eProd
      let eTotal : (LinearMap.BilinMap.toQuadraticMap B).IsometryEquiv
          (QuadraticMap.weightedSumSquares ℝ weights) :=
        { toLinearEquiv := eLin
          map_app' := fun v => by
            obtain ⟨⟨c, w'⟩, rfl⟩ := decompEquiv.surjective v
            have heProd : eLin (decompEquiv (c, w')) = Sum.elim c (eW w') := by
              ext s
              rcases s with i | j <;>
                simp [eLin, eProd, eSum, Equiv.sumArrowEquivProdArrow]
            change QuadraticMap.weightedSumSquares ℝ weights (eLin (decompEquiv (c, w'))) =
              (LinearMap.BilinMap.toQuadraticMap B) (decompEquiv (c, w'))
            rw [heProd, QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type]
            simp only [Sum.elim_inl, Sum.elim_inr]
            have h1 : ∑ i : Fin 2, weights (.inl i) • (c i * c i) =
                B u u * (c 0 * c 0) + B u u * (c 1 * c 1) := by
              rw [Fin.sum_univ_two]
              simp [weights, smul_eq_mul]
            have h2 : ∑ j : Fin (Module.finrank ℝ W), weights (.inr j) • (eW w' j * eW w' j) =
                (LinearMap.BilinMap.toQuadraticMap B_W) w' := by
              have hm := (eW.map_app w').symm
              rw [QuadraticMap.weightedSumSquares_apply] at hm
              simpa [weights] using hm.symm
            rw [h1, h2]
            change B u u * (c 0 * c 0) + B u u * (c 1 * c 1) + B w'.1 w'.1 =
              B (c 0 • u + c 1 • J u + w'.1) (c 0 • u + c 1 • J u + w'.1)
            have hw'u : B w'.1 u = 0 := by rw [hSymm']; exact w'.2.1
            have hw'Ju : B w'.1 (J u) = 0 := by rw [hSymm']; exact w'.2.2
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hJu_orth, hJu_orth', hJu_sq, w'.2.1, w'.2.2, hw'u, hw'Ju]
            ring }
      have hsigTotal : sigPos (LinearMap.BilinMap.toQuadraticMap B) =
          { p : Fin 2 ⊕ Fin (Module.finrank ℝ W) | 0 < weights p }.ncard :=
        QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨eTotal⟩
      have hsigW : sigPos (LinearMap.BilinMap.toQuadraticMap B_W) =
          { j : Fin (Module.finrank ℝ W) | 0 < w j }.ncard :=
        QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨eW⟩
      have hncard : { p : Fin 2 ⊕ Fin (Module.finrank ℝ W) | 0 < weights p }.ncard =
          { i : Fin 2 | 0 < B u u }.ncard +
            { j : Fin (Module.finrank ℝ W) | 0 < w j }.ncard := by
        have hS : { p : Fin 2 ⊕ Fin (Module.finrank ℝ W) | 0 < weights p } =
            ((Finset.univ.filter (fun p : Fin 2 ⊕ Fin (Module.finrank ℝ W) => 0 < weights p) :
              Finset _) : Set _) := by
          ext p; simp
        have hS1 : { i : Fin 2 | 0 < B u u } =
            ((Finset.univ.filter (fun _ : Fin 2 => 0 < B u u) : Finset (Fin 2)) : Set (Fin 2)) := by
          ext i; simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hS2 : { j : Fin (Module.finrank ℝ W) | 0 < w j } =
            ((Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) => 0 < w j) : Finset _) :
              Set _) := by
          ext j; simp
        rw [hS, hS1, hS2, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        have hpart : (Finset.univ.filter (fun p : Fin 2 ⊕ Fin (Module.finrank ℝ W) =>
            0 < weights p)).card =
            (Finset.univ.filter (fun i : Fin 2 => 0 < weights (.inl i))).card +
            (Finset.univ.filter (fun j : Fin (Module.finrank ℝ W) => 0 < weights (.inr j))).card := by
          simp only [Finset.card_filter, Fintype.sum_sum_type]
        by_cases hpos : 0 < B u u
        · simp [weights, hpos] at hpart ⊢; exact hpart
        · simp [weights, hpos] at hpart ⊢; exact hpart
      have h2even : Even ({ i : Fin 2 | 0 < B u u }.ncard) := by
        have hS1 : { i : Fin 2 | 0 < B u u } =
            ((Finset.univ.filter (fun _ : Fin 2 => 0 < B u u) : Finset (Fin 2)) : Set (Fin 2)) := by
          ext i; simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hS1, Set.ncard_coe_finset]
        by_cases hpos : 0 < B u u
        · simp [hpos]
        · simp [hpos]
      rw [hsigTotal, hncard, ← hsigW]
      exact h2even.add hIH

/-- Any finite-dimensional real nondegenerate symmetric bilinear form admitting an orthogonal
complex structure `J^2 = -I` has even positive inertia index `sigPos`. -/
theorem even_sigPos_of_orthogonal_complex_structure
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (J : V →ₗ[ℝ] V) (hJ_sq : ∀ v : V, J (J v) = -v)
    (hJ_iso : ∀ u v : V, B (J u) (J v) = B u v) :
    Even (sigPos (LinearMap.BilinMap.toQuadraticMap B)) :=
  even_sigPos_of_orthogonal_complex_structure_aux (Module.finrank ℝ V) rfl B hSymm hND J
    hJ_sq hJ_iso

/-- The `(5, 5)` split bilinear form has positive inertia index `5`. -/
theorem sigPos_splitBilin : sigPos (LinearMap.BilinMap.toQuadraticMap splitBilin) = 5 := by
  let w : SplitIndex → ℝ := Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1)
  let Qw := QuadraticMap.weightedSumSquares ℝ w
  let e : (LinearMap.BilinMap.toQuadraticMap splitBilin).IsometryEquiv Qw :=
    { toLinearEquiv := LinearEquiv.refl ℝ (SplitIndex → ℝ)
      map_app' := fun v => by
        change Qw v = splitBilin v v
        rw [QuadraticMap.weightedSumSquares_apply, splitBilin_apply, Fintype.sum_sum_type,
          dotProduct, Fintype.sum_sum_type]
        simp only [w, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, one_mul, neg_mul,
          splitMetric, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply, zero_mul,
          Finset.sum_const_zero, add_zero, zero_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
          simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
          simp [mul_neg] }
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩]
  have hset : { p : SplitIndex | 0 < w p } =
      ((Finset.univ.filter (fun p : SplitIndex => 0 < w p) : Finset SplitIndex) : Set SplitIndex) := by
    ext p; simp
  rw [hset, Set.ncard_coe_finset]
  have hfilter : Finset.univ.filter (fun p : SplitIndex => 0 < w p) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext p
    rcases p with i | i <;> simp [w]
  rw [hfilter, Finset.card_map, Finset.card_fin]

/-- **Complex-structure obstruction in `O(5, 5)` on `Mat55`**: there is no `splitMetric`-orthogonal
matrix `J` with `J * J = -1`. -/
theorem no_orthogonal_complex_structure_55 :
    ¬ ∃ J : Mat55, Jᵀ * splitMetric * J = splitMetric ∧ J * J = -1 := by
  rintro ⟨J, hJ_orth, hJ_sq⟩
  have heven := even_sigPos_of_orthogonal_complex_structure splitBilin splitBilin_symm
    splitBilin_nondegenerate J.mulVecLin
    (fun v => by
      change J *ᵥ (J *ᵥ v) = -v
      rw [Matrix.mulVec_mulVec, hJ_sq, Matrix.neg_mulVec, Matrix.one_mulVec])
    (fun u v => by
      rw [splitBilin_apply, splitBilin_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        ← mul_assoc, hJ_orth, Matrix.dotProduct_mulVec])
  rw [sigPos_splitBilin] at heven
  exact absurd heven (by decide)

/-- **Complex-structure obstruction on `OrthogonalGroup55`**: no element `J ∈ O(5, 5)` satisfies
`J^2 = -1`. -/
theorem no_orthogonal_complex_structure_orthogonalGroup55 :
    ¬ ∃ J : OrthogonalGroup55,
      ((J : GL10) : O55Matrix) * ((J : GL10) : O55Matrix) = -1 := by
  rintro ⟨J, hJ_sq⟩
  apply no_orthogonal_complex_structure_55
  refine ⟨gl10ToSplitMat J.1, (mem_OrthogonalGroup55_iff_splitMetric J.1).mp J.2, ?_⟩
  have h := congrArg mat55EquivO55Matrix.symm hJ_sq
  rw [map_mul, map_neg, map_one] at h
  exact h

/-! ## Part 2 (R3.c2): Symmetry Subgroups inside `O(5, 5)` -/

/-! ### 2.1 Maximal Compact `K = O(5) × O(5)` and `K_SO5xSO5 = SO(5) × SO(5) ≤ SO_0(5, 5)` -/

/-- Group embedding `O(5) × O(5) →* O(5, 5)` placing `(A, B)` on the `(5, 5)` block diagonal. -/
def embedO5xO5 :
    Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ →* OrthogonalGroup55 where
  toFun p :=
    let M : Mat55 := Matrix.fromBlocks p.1.1 0 0 p.2.1
    let Minv : Mat55 := Matrix.fromBlocks p.1.1ᵀ 0 0 p.2.1ᵀ
    have hA1 : p.1.1 * p.1.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (n := Fin 5) (R := ℝ)).mp p.1.2
    have hA2 : p.1.1ᵀ * p.1.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin 5) (R := ℝ)).mp p.1.2
    have hB1 : p.2.1 * p.2.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (n := Fin 5) (R := ℝ)).mp p.2.2
    have hB2 : p.2.1ᵀ * p.2.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin 5) (R := ℝ)).mp p.2.2
    have hMul : M * Minv = 1 := by
      simp only [M, Minv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, hA1, hB1, Matrix.fromBlocks_one]
    have hInvMul : Minv * M = 1 := by
      simp only [M, Minv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, hA2, hB2, Matrix.fromBlocks_one]
    let g : GL10 := ⟨mat55EquivO55Matrix M, mat55EquivO55Matrix Minv,
      by rw [← map_mul, hMul, map_one], by rw [← map_mul, hInvMul, map_one]⟩
    ⟨g, (mem_OrthogonalGroup55_iff_splitMetric g).mpr (by
      have hg : gl10ToSplitMat g = M := by
        change mat55EquivO55Matrix.symm (mat55EquivO55Matrix M) = M
        simp
      rw [hg]
      simp only [M, splitMetric, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_zero, Matrix.mul_zero, add_zero, zero_add,
        Matrix.mul_one, Matrix.mul_neg, zero_mul, hA2]
      rw [Matrix.neg_mul, hB2])⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change mat55EquivO55Matrix (Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]
  map_mul' p q := by
    apply Subtype.ext
    apply Units.ext
    change mat55EquivO55Matrix (Matrix.fromBlocks (p.1.1 * q.1.1) 0 0 (p.2.1 * q.2.1)) =
      mat55EquivO55Matrix (Matrix.fromBlocks p.1.1 0 0 p.2.1) *
        mat55EquivO55Matrix (Matrix.fromBlocks q.1.1 0 0 q.2.1)
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp

/-- Maximal compact subgroup `K = O(5) × O(5)` inside `OrthogonalGroup55`. -/
def K_O5xO5 : Subgroup OrthogonalGroup55 :=
  embedO5xO5.range

theorem block11_embedO5xO5
    (p : Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ) :
    block11 (embedO5xO5 p) = p.1.1 := by
  change (mat55EquivO55Matrix.symm (mat55EquivO55Matrix (Matrix.fromBlocks p.1.1 0 0 p.2.1))).toBlocks₁₁ =
    p.1.1
  simp

theorem block12_embedO5xO5
    (p : Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ) :
    block12 (embedO5xO5 p) = 0 := by
  change (mat55EquivO55Matrix.symm (mat55EquivO55Matrix (Matrix.fromBlocks p.1.1 0 0 p.2.1))).toBlocks₁₂ =
    0
  simp

theorem block21_embedO5xO5
    (p : Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ) :
    block21 (embedO5xO5 p) = 0 := by
  change (mat55EquivO55Matrix.symm (mat55EquivO55Matrix (Matrix.fromBlocks p.1.1 0 0 p.2.1))).toBlocks₂₁ =
    0
  simp

theorem block22_embedO5xO5
    (p : Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ) :
    block22 (embedO5xO5 p) = p.2.1 := by
  change (mat55EquivO55Matrix.symm (mat55EquivO55Matrix (Matrix.fromBlocks p.1.1 0 0 p.2.1))).toBlocks₂₂ =
    p.2.1
  simp

theorem embedO5xO5_injective : Function.Injective embedO5xO5 := by
  intro p q hpq
  have h1 : block11 (embedO5xO5 p) = block11 (embedO5xO5 q) := congrArg block11 hpq
  have h2 : block22 (embedO5xO5 p) = block22 (embedO5xO5 q) := congrArg block22 hpq
  rw [block11_embedO5xO5, block11_embedO5xO5] at h1
  rw [block22_embedO5xO5, block22_embedO5xO5] at h2
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- Group isomorphism `O(5) × O(5) ≃* K_O5xO5`. -/
def K_O5xO5_mulEquiv :
    (Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ) ≃* K_O5xO5 :=
  rangeMulEquiv embedO5xO5 embedO5xO5_injective

theorem mem_K_O5xO5_iff (g : OrthogonalGroup55) :
    g ∈ K_O5xO5 ↔ block12 g = 0 ∧ block21 g = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨block12_embedO5xO5 p, block21_embedO5xO5 p⟩
  · rintro ⟨h12, h21⟩
    have hA : block11 g ∈ Matrix.orthogonalGroup (Fin 5) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff' (n := Fin 5) (R := ℝ)]
      have hsub := block11_transpose_mul_self_sub g
      rw [h21, Matrix.transpose_zero, Matrix.zero_mul, sub_zero] at hsub
      exact hsub
    have hB : block22 g ∈ Matrix.orthogonalGroup (Fin 5) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff' (n := Fin 5) (R := ℝ)]
      have hsub := block22_transpose_mul_self_sub g
      rw [h12, Matrix.transpose_zero, Matrix.zero_mul, sub_zero] at hsub
      exact hsub
    refine ⟨(⟨block11 g, hA⟩, ⟨block22 g, hB⟩), ?_⟩
    apply Subtype.ext
    apply Units.ext
    apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (embedO5xO5 (⟨block11 g, hA⟩, ⟨block22 g, hB⟩)).1 = gl10ToSplitMat g.1
    rw [gl10ToSplitMat_eq_fromBlocks g, h12, h21]
    change mat55EquivO55Matrix.symm (mat55EquivO55Matrix (Matrix.fromBlocks (block11 g) 0 0 (block22 g))) = _
    simp

theorem mem_K_O5xO5_iff_commutes_splitMetric (g : OrthogonalGroup55) :
    g ∈ K_O5xO5 ↔ gl10ToSplitMat g.1 * splitMetric = splitMetric * gl10ToSplitMat g.1 := by
  rw [mem_K_O5xO5_iff, gl10ToSplitMat_eq_fromBlocks g, splitMetric,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  constructor
  · rintro ⟨h12, h21⟩
    simp [h12, h21]
  · intro hcomm
    have h12 : -block12 g = block12 g := by
      simpa using congrArg Matrix.toBlocks₁₂ hcomm
    have h21 : block21 g = -block21 g := by
      simpa using congrArg Matrix.toBlocks₂₁ hcomm
    constructor
    · ext i j
      have hij : -(block12 g i j) = block12 g i j := congrFun (congrFun h12 i) j
      simp only [Matrix.zero_apply]
      linarith
    · ext i j
      have hij : block21 g i j = -(block21 g i j) := congrFun (congrFun h21 i) j
      simp only [Matrix.zero_apply]
      linarith

/-- Group embedding `SO(5) × SO(5) →* O(5, 5)`. -/
def embedSO5xSO5 :
    Matrix.specialOrthogonalGroup (Fin 5) ℝ × Matrix.specialOrthogonalGroup (Fin 5) ℝ →*
      OrthogonalGroup55 where
  toFun p := embedO5xO5 (⟨p.1.1, p.1.2.1⟩, ⟨p.2.1, p.2.2.1⟩)
  map_one' := by
    change embedO5xO5 1 = 1
    exact map_one embedO5xO5
  map_mul' p q := by
    change embedO5xO5 ((⟨p.1.1, p.1.2.1⟩, ⟨p.2.1, p.2.2.1⟩) *
      (⟨q.1.1, q.1.2.1⟩, ⟨q.2.1, q.2.2.1⟩)) = _
    exact map_mul embedO5xO5 _ _

/-- Identity-component maximal compact subgroup `K_SO5xSO5 = SO(5) × SO(5)` inside `O(5, 5)`. -/
def K_SO5xSO5 : Subgroup OrthogonalGroup55 :=
  embedSO5xSO5.range

theorem embedSO5xSO5_injective : Function.Injective embedSO5xSO5 := by
  intro p q hpq
  have hpq' := embedO5xO5_injective hpq
  have h1 : p.1.1 = q.1.1 := congrArg (fun r => r.1.1) hpq'
  have h2 : p.2.1 = q.2.1 := congrArg (fun r => r.2.1) hpq'
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- Group isomorphism `SO(5) × SO(5) ≃* K_SO5xSO5`. -/
def K_SO5xSO5_mulEquiv :
    (Matrix.specialOrthogonalGroup (Fin 5) ℝ × Matrix.specialOrthogonalGroup (Fin 5) ℝ) ≃*
      K_SO5xSO5 :=
  rangeMulEquiv embedSO5xSO5 embedSO5xSO5_injective

theorem K_SO5xSO5_le_K_O5xO5 : K_SO5xSO5 ≤ K_O5xO5 := by
  rintro g ⟨p, rfl⟩
  exact ⟨_, rfl⟩

theorem K_SO5xSO5_le_SO0_55 : K_SO5xSO5 ≤ SO0_55 := by
  rintro g ⟨p, rfl⟩
  rw [mem_SO0_55_iff]
  change 0 < (block11 (embedO5xO5 _)).det ∧ 0 < (block22 (embedO5xO5 _)).det
  rw [block11_embedO5xO5, block22_embedO5xO5]
  change 0 < p.1.1.det ∧ 0 < p.2.1.det
  exact ⟨by rw [(Matrix.mem_specialOrthogonalGroup_iff.mp p.1.2).2]; exact one_pos,
    by rw [(Matrix.mem_specialOrthogonalGroup_iff.mp p.2.2).2]; exact one_pos⟩

private theorem det_eq_one_or_neg_one_of_orthogonal5 {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 5) ℝ) : A.det = 1 ∨ A.det = -1 := by
  have hdet := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (n := Fin 5) (R := ℝ)).mp hA)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  exact sq_eq_one_iff.mp (by simpa [pow_two] using hdet)

theorem K_SO5xSO5_eq_K_O5xO5_inf_SO0 : K_SO5xSO5 = K_O5xO5 ⊓ SO0_55 := by
  refine le_antisymm (le_inf K_SO5xSO5_le_K_O5xO5 K_SO5xSO5_le_SO0_55) ?_
  rintro g ⟨⟨p, rfl⟩, hSO0⟩
  change embedO5xO5 p ∈ SO0_55 at hSO0
  rw [mem_SO0_55_iff, block11_embedO5xO5, block22_embedO5xO5] at hSO0
  have hdet1 := det_eq_one_or_neg_one_of_orthogonal5 p.1.2
  have hdet2 := det_eq_one_or_neg_one_of_orthogonal5 p.2.2
  have hp1_det : p.1.1.det = 1 := by
    generalize p.1.1.det = d1 at hdet1 hSO0 ⊢
    rcases hdet1 with h | h <;> [exact h; linarith [hSO0.1]]
  have hp2_det : p.2.1.det = 1 := by
    generalize p.2.1.det = d2 at hdet2 hSO0 ⊢
    rcases hdet2 with h | h <;> [exact h; linarith [hSO0.2]]
  have hp1 : p.1.1 ∈ Matrix.specialOrthogonalGroup (Fin 5) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨p.1.2, hp1_det⟩
  have hp2 : p.2.1 ∈ Matrix.specialOrthogonalGroup (Fin 5) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨p.2.2, hp2_det⟩
  refine ⟨(⟨p.1.1, hp1⟩, ⟨p.2.1, hp2⟩), rfl⟩

theorem mem_K_SO5xSO5_iff (g : OrthogonalGroup55) :
    g ∈ K_SO5xSO5 ↔
      block12 g = 0 ∧ block21 g = 0 ∧ (block11 g).det = 1 ∧ (block22 g).det = 1 := by
  rw [K_SO5xSO5_eq_K_O5xO5_inf_SO0]
  constructor
  · rintro ⟨hgK, hgSO⟩
    obtain ⟨h12, h21⟩ := (mem_K_O5xO5_iff g).mp hgK
    obtain ⟨p, hp⟩ := hgK
    have hd1 : (block11 g).det = 1 ∨ (block11 g).det = -1 := by
      rw [← hp, block11_embedO5xO5]
      exact det_eq_one_or_neg_one_of_orthogonal5 p.1.2
    have hd2 : (block22 g).det = 1 ∨ (block22 g).det = -1 := by
      rw [← hp, block22_embedO5xO5]
      exact det_eq_one_or_neg_one_of_orthogonal5 p.2.2
    change g ∈ SO0_55 at hgSO
    rw [mem_SO0_55_iff] at hgSO
    refine ⟨h12, h21, ?_, ?_⟩
    · generalize (block11 g).det = d1 at hd1 hgSO ⊢
      rcases hd1 with h | h <;> [exact h; linarith [hgSO.1]]
    · generalize (block22 g).det = d2 at hd2 hgSO ⊢
      rcases hd2 with h | h <;> [exact h; linarith [hgSO.2]]
  · rintro ⟨h12, h21, hd1, hd2⟩
    refine ⟨(mem_K_O5xO5_iff g).mpr ⟨h12, h21⟩, (mem_SO0_55_iff g).mpr ?_⟩
    rw [hd1, hd2]
    exact ⟨one_pos, one_pos⟩

/-- `K_SO5xSO5` viewed as a subgroup of `SO0_55` (for the symmetric-space quotient `M_{5,5}`). -/
def K_SO5xSO5_subgroupOf_SO0 : Subgroup SO0_55 :=
  K_SO5xSO5.subgroupOf SO0_55

/-- Group isomorphism `SO(5) × SO(5) ≃* K_SO5xSO5_subgroupOf_SO0`. -/
def K_SO5xSO5_subgroupOf_SO0_mulEquiv :
    (Matrix.specialOrthogonalGroup (Fin 5) ℝ × Matrix.specialOrthogonalGroup (Fin 5) ℝ) ≃*
      K_SO5xSO5_subgroupOf_SO0 :=
  K_SO5xSO5_mulEquiv.trans
    { toFun := fun x => ⟨⟨x.1, K_SO5xSO5_le_SO0_55 x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }

theorem K_SO5xSO5_lt_K_O5xO5 : K_SO5xSO5 < K_O5xO5 := by
  refine lt_of_le_of_ne K_SO5xSO5_le_K_O5xO5 ?_
  intro heq
  have hmem : coordinateReflectionElement ∈ K_O5xO5 := by
    rw [mem_K_O5xO5_iff]
    have hsplit : gl10ToSplitMat coordinateReflectionElement.1 =
        Matrix.fromBlocks (Matrix.diagonal (fun i : Fin 5 => if i = 0 then (-1 : ℝ) else 1))
          0 0 1 := by
      apply mat55EquivO55Matrix.injective
      rw [gl10ToSplitMat, AlgEquiv.apply_symm_apply]
      change (coordinateReflectionGL : O55Matrix) = _
      rw [coordinateReflectionGL_val]
      ext i j
      obtain ⟨s, rfl⟩ := (@finSumFinEquiv 5 5).surjective i
      obtain ⟨t, rfl⟩ := (@finSumFinEquiv 5 5).surjective j
      simp only [mat55EquivO55Matrix, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rcases s with a | a <;> rcases t with b | b
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, coordinateReflection,
          finSumFinEquiv, Equiv.coe_fn_mk, Fin.coe_castAdd, Fin.ext_iff]
        by_cases hab : a = b
        · subst hab
          by_cases ha0 : a = 0 <;> simp [ha0]
        · have hne : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
          simp [hab, hne]
      · have hne : (@finSumFinEquiv 5 5) (Sum.inl a) ≠ (@finSumFinEquiv 5 5) (Sum.inr b) :=
          finSumFinEquiv.injective.ne (by simp)
        simp [Matrix.fromBlocks_apply₁₂, coordinateReflection, Matrix.diagonal_apply, hne]
      · have hne : (@finSumFinEquiv 5 5) (Sum.inr a) ≠ (@finSumFinEquiv 5 5) (Sum.inl b) :=
          finSumFinEquiv.injective.ne (by simp)
        simp [Matrix.fromBlocks_apply₂₁, coordinateReflection, Matrix.diagonal_apply, hne]
      · have hne0 : (@finSumFinEquiv 5 5) (Sum.inr a) ≠ 0 := by
          intro h
          have h' := congrArg Fin.val h
          simp [finSumFinEquiv] at h'
        have heq_iff :
            (@finSumFinEquiv 5 5) (Sum.inr a) = (@finSumFinEquiv 5 5) (Sum.inr b) ↔ a = b :=
          finSumFinEquiv.injective.eq_iff.trans (by simp)
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, coordinateReflection,
          Matrix.diagonal_apply, heq_iff]
        by_cases hab : a = b
        · subst hab; simp [hne0]
        · simp [hab]
    rw [block12, block21, hsplit]
    simp
  rw [← heq] at hmem
  exact coordinateReflectionElement_not_mem_special
    (SO0_55_le_specialOrthogonal55 (K_SO5xSO5_le_SO0_55 hmem))

private def rationalBoostMat (sgn : ℝ) : Mat55 :=
  Matrix.fromBlocks
    (1 + (1 / 4 : ℝ) • Matrix.single (0 : Fin 5) (0 : Fin 5) (1 : ℝ))
    ((sgn * (3 / 4 : ℝ)) • Matrix.single (0 : Fin 5) (0 : Fin 5) (1 : ℝ))
    ((sgn * (3 / 4 : ℝ)) • Matrix.single (0 : Fin 5) (0 : Fin 5) (1 : ℝ))
    (1 + (1 / 4 : ℝ) • Matrix.single (0 : Fin 5) (0 : Fin 5) (1 : ℝ))

private theorem single00_mul_single00 :
    Matrix.single (0 : Fin 5) (0 : Fin 5) (1 : ℝ) * Matrix.single (0 : Fin 5) (0 : Fin 5) (1 : ℝ) =
      Matrix.single (0 : Fin 5) (0 : Fin 5) (1 : ℝ) := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (0 : Fin 5) (fun k _ hk => by simp [Ne.symm hk])
    (by simp)]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [Matrix.single_apply, hi, hj, eq_comm]

private theorem rationalBoostMat_mul :
    rationalBoostMat 1 * rationalBoostMat (-1) = (1 : Mat55) := by
  let S : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single (0 : Fin 5) (0 : Fin 5) (1 : ℝ)
  have hS : S * S = S := single00_mul_single00
  have h11 : (1 + (1 / 4 : ℝ) • S) * (1 + (1 / 4 : ℝ) • S) +
      ((1 * (3 / 4 : ℝ)) • S) * (((-1 : ℝ) * (3 / 4 : ℝ)) • S) = 1 := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hS]
    rw [add_assoc, ← add_smul, ← add_smul]
    norm_num
  have h12 : (1 + (1 / 4 : ℝ) • S) * (((-1 : ℝ) * (3 / 4 : ℝ)) • S) +
      ((1 * (3 / 4 : ℝ)) • S) * (1 + (1 / 4 : ℝ) • S) = 0 := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hS]
    rw [add_comm ((3 / 4 : ℝ) • S) _, add_assoc, ← add_smul, ← add_smul]
    norm_num
  rw [rationalBoostMat, rationalBoostMat, Matrix.fromBlocks_multiply]
  change Matrix.fromBlocks
    ((1 + (1 / 4 : ℝ) • S) * (1 + (1 / 4 : ℝ) • S) +
      ((1 * (3 / 4 : ℝ)) • S) * (((-1 : ℝ) * (3 / 4 : ℝ)) • S))
    ((1 + (1 / 4 : ℝ) • S) * (((-1 : ℝ) * (3 / 4 : ℝ)) • S) +
      ((1 * (3 / 4 : ℝ)) • S) * (1 + (1 / 4 : ℝ) • S))
    (((1 * (3 / 4 : ℝ)) • S) * (1 + (1 / 4 : ℝ) • S) +
      (1 + (1 / 4 : ℝ) • S) * (((-1 : ℝ) * (3 / 4 : ℝ)) • S))
    (((1 * (3 / 4 : ℝ)) • S) * (((-1 : ℝ) * (3 / 4 : ℝ)) • S) +
      (1 + (1 / 4 : ℝ) • S) * (1 + (1 / 4 : ℝ) • S)) = 1
  rw [h11, h12, add_comm (((1 * (3 / 4 : ℝ)) • S) * (1 + (1 / 4 : ℝ) • S)) _, h12,
    add_comm (((1 * (3 / 4 : ℝ)) • S) * (((-1 : ℝ) * (3 / 4 : ℝ)) • S)) _, h11,
    Matrix.fromBlocks_one]

private theorem rationalBoostMat_orth :
    (rationalBoostMat 1)ᵀ * splitMetric * rationalBoostMat 1 = splitMetric := by
  let S : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single (0 : Fin 5) (0 : Fin 5) (1 : ℝ)
  have hS : S * S = S := single00_mul_single00
  have hST : Sᵀ = S := by
    ext i j; simp [S, Matrix.single_apply, Matrix.transpose_apply, and_comm]
  have h11 : (1 + (1 / 4 : ℝ) • S) * (1 + (1 / 4 : ℝ) • S) +
      (-((3 / 4 : ℝ) • S)) * ((3 / 4 : ℝ) • S) = 1 := by
    ext i j
    simp only [Matrix.neg_mul, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hS, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, S, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have h12 : (1 + (1 / 4 : ℝ) • S) * ((3 / 4 : ℝ) • S) +
      (-((3 / 4 : ℝ) • S)) * (1 + (1 / 4 : ℝ) • S) = 0 := by
    ext i j
    simp only [Matrix.neg_mul, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hS, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, S, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have h22 : ((3 / 4 : ℝ) • S) * ((3 / 4 : ℝ) • S) +
      (-(1 + (1 / 4 : ℝ) • S)) * (1 + (1 / 4 : ℝ) • S) = -1 := by
    ext i j
    simp only [Matrix.neg_mul, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hS, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, S, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> norm_num
  rw [rationalBoostMat, splitMetric, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    hST, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, one_mul,
    add_zero, zero_add, Matrix.fromBlocks_inj]
  have h21 : ((3 / 4 : ℝ) • S) * (1 + (1 / 4 : ℝ) • S) +
      (-(1 + (1 / 4 : ℝ) • S)) * ((3 / 4 : ℝ) • S) = 0 := by
    ext i j
    simp only [Matrix.neg_mul, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hS, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, S, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Matrix.neg_mul, S] using h11
  · simpa [Matrix.neg_mul, S] using h12
  · simpa [Matrix.neg_mul, S] using h21
  · simpa [Matrix.neg_mul, S] using h22

theorem K_SO5xSO5_lt_SO0_55 : K_SO5xSO5 < SO0_55 := by
  refine lt_of_le_of_ne K_SO5xSO5_le_SO0_55 ?_
  intro heq
  have hmul : rationalBoostMat 1 * rationalBoostMat (-1) = 1 := rationalBoostMat_mul
  have hinv : rationalBoostMat (-1) * rationalBoostMat 1 = 1 := by
    have h := congrArg Matrix.transpose hmul
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    have hT1 : (rationalBoostMat 1)ᵀ = rationalBoostMat 1 := by
      rw [rationalBoostMat, Matrix.fromBlocks_transpose]
      simp [Matrix.transpose_single]
    have hTm1 : (rationalBoostMat (-1))ᵀ = rationalBoostMat (-1) := by
      rw [rationalBoostMat, Matrix.fromBlocks_transpose]
      simp [Matrix.transpose_single]
    rwa [hT1, hTm1] at h
  let gGL : GL10 := ⟨mat55EquivO55Matrix (rationalBoostMat 1),
    mat55EquivO55Matrix (rationalBoostMat (-1)),
    by rw [← map_mul, hmul, map_one], by rw [← map_mul, hinv, map_one]⟩
  have hgGL_split : gl10ToSplitMat gGL = rationalBoostMat 1 := by
    change mat55EquivO55Matrix.symm (mat55EquivO55Matrix (rationalBoostMat 1)) = rationalBoostMat 1
    simp
  let g : OrthogonalGroup55 :=
    ⟨gGL, (mem_OrthogonalGroup55_iff_splitMetric gGL).mpr (by rw [hgGL_split]; exact rationalBoostMat_orth)⟩
  have hdiag : (1 + (1 / 4 : ℝ) • Matrix.single (0 : Fin 5) 0 (1 : ℝ)) =
      Matrix.diagonal (fun i : Fin 5 => if i = 0 then (5 / 4 : ℝ) else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, Matrix.single_apply]
  have hdet : (1 + (1 / 4 : ℝ) • Matrix.single (0 : Fin 5) 0 (1 : ℝ)).det = 5 / 4 := by
    rw [hdiag, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_five]
  have hgSO : g ∈ SO0_55 := by
    rw [mem_SO0_55_iff]
    change 0 < (gl10ToSplitMat gGL).toBlocks₁₁.det ∧ 0 < (gl10ToSplitMat gGL).toBlocks₂₂.det
    rw [hgGL_split, rationalBoostMat]
    change 0 < (1 + (1 / 4 : ℝ) • Matrix.single (0 : Fin 5) 0 (1 : ℝ)).det ∧
      0 < (1 + (1 / 4 : ℝ) • Matrix.single (0 : Fin 5) 0 (1 : ℝ)).det
    rw [hdet]
    norm_num
  rw [← heq, mem_K_SO5xSO5_iff] at hgSO
  have h12 : block12 g = 0 := hgSO.1
  have h00 := congrFun (congrFun h12 0) 0
  change (gl10ToSplitMat gGL).toBlocks₁₂ 0 0 = 0 at h00
  rw [hgGL_split, rationalBoostMat] at h00
  change ((1 * (3 / 4 : ℝ)) • Matrix.single (0 : Fin 5) 0 (1 : ℝ)) 0 0 = 0 at h00
  simp at h00

theorem K_SO5xSO5_noncomm :
    ∃ x y : K_SO5xSO5, x * y ≠ y * x := by
  have hSO5 : ∀ (A : Matrix (Fin 5) (Fin 5) ℝ), Aᵀ * A = 1 → A.det = 1 →
      A ∈ Matrix.specialOrthogonalGroup (Fin 5) ℝ :=
    fun A hO hD => ⟨(Matrix.mem_orthogonalGroup_iff' (n := Fin 5) (R := ℝ)).mpr hO, hD⟩
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.diagonal (fun i : Fin 5 => if i.val < 2 then (-1 : ℝ) else 1)
  let σ : Equiv.Perm (Fin 5) := Equiv.swap (1 : Fin 5) 2
  let P : Matrix (Fin 5) (Fin 5) ℝ := fun i j => if i = σ j then 1 else 0
  let D : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.diagonal (fun j : Fin 5 => if j = 1 then (-1 : ℝ) else 1)
  let B : Matrix (Fin 5) (Fin 5) ℝ := P * D
  have hAO : Aᵀ * A = 1 := by
    ext i j
    simp only [A, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs <;> norm_num
  have hAdet : A.det = 1 := by
    rw [Matrix.det_diagonal]
    norm_num [A, Fin.prod_univ_five]
  have hPO : Pᵀ * P = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum : ∀ k : Fin 5, Pᵀ i k * P k j =
        if k = σ i then (if σ i = σ j then 1 else 0) else 0 := by
      intro k
      by_cases hk : k = σ i
      · subst hk; rw [Matrix.transpose_apply]; simp [P]
      · rw [Matrix.transpose_apply]; simp [P, hk]
    simp_rw [hsum]
    rw [Finset.sum_eq_single (σ i) (fun k _ hk => by simp [hk]) (by simp)]
    simp [σ.injective.eq_iff, Matrix.one_apply]
  have hDO : Dᵀ * D = 1 := by
    ext i j
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs <;> norm_num
  have hBO : Bᵀ * B = 1 := by
    calc
      Bᵀ * B = Dᵀ * (Pᵀ * P) * D := by dsimp [B]; rw [Matrix.transpose_mul]; noncomm_ring
      _ = Dᵀ * D := by rw [hPO, mul_one]
      _ = 1 := hDO
  have hBdet : B.det = 1 := by
    have hP_eq : P = (1 : Matrix (Fin 5) (Fin 5) ℝ).submatrix ⇑(σ⁻¹) id := by
      ext i j
      simp only [P, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      have h : (σ⁻¹ : Equiv.Perm (Fin 5)) i = j ↔ i = σ j := Equiv.Perm.inv_eq_iff_eq
      change (if i = σ j then (1 : ℝ) else 0) = if (σ⁻¹ : Equiv.Perm (Fin 5)) i = j then 1 else 0
      by_cases h1 : i = σ j
      · rw [if_pos h1, if_pos (h.mpr h1)]
      · rw [if_neg h1, if_neg (mt h.mp h1)]
    rw [show B = P * D from rfl, Matrix.det_mul, hP_eq, Matrix.det_permute, Matrix.det_one,
      mul_one, Equiv.Perm.sign_inv, Matrix.det_diagonal]
    have hswap : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by decide)
    rw [hswap]
    norm_num [D, Fin.prod_univ_five]
  let aSO : Matrix.specialOrthogonalGroup (Fin 5) ℝ := ⟨A, hSO5 A hAO hAdet⟩
  let bSO : Matrix.specialOrthogonalGroup (Fin 5) ℝ := ⟨B, hSO5 B hBO hBdet⟩
  refine ⟨⟨embedSO5xSO5 (aSO, 1), ⟨(aSO, 1), rfl⟩⟩,
    ⟨embedSO5xSO5 (bSO, 1), ⟨(bSO, 1), rfl⟩⟩, ?_⟩
  intro hcomm
  have h11 := congrArg (fun z : K_SO5xSO5 => block11 z.1) hcomm
  change block11 (embedSO5xSO5 (aSO, 1) * embedSO5xSO5 (bSO, 1)) =
    block11 (embedSO5xSO5 (bSO, 1) * embedSO5xSO5 (aSO, 1)) at h11
  rw [← map_mul, ← map_mul] at h11
  dsimp only [embedSO5xSO5, MonoidHom.coe_mk, OneHom.coe_mk] at h11
  rw [block11_embedO5xO5, block11_embedO5xO5] at h11
  have h12 := congrFun (congrFun h11 1) 2
  have hσ0 : σ 0 = 0 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 1 := by decide
  have hσ3 : σ 3 = 3 := by decide
  have hσ4 : σ 4 = 4 := by decide
  have hL : (aSO.1 * bSO.1) 1 2 = -1 := by
    change (A * (P * D)) 1 2 = -1
    rw [← Matrix.mul_assoc]
    dsimp [A, D]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [P, hσ2]
  have hR : (bSO.1 * aSO.1) 1 2 = 1 := by
    change ((P * D) * A) 1 2 = 1
    dsimp [A, D]
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp [P, hσ2]
  change (aSO.1 * bSO.1) 1 2 = (bSO.1 * aSO.1) 1 2 at h12
  rw [hL, hR] at h12
  norm_num at h12

/-! ### 2.2 `GL(5, ℝ)` Para-Kähler Levi Subgroup and `Cl55ParaKahlerMetric` Bridge -/

/-- Block-diagonal Levi matrix `diag(g, (g⁻¹)ᵀ)` in the Witt/null basis. -/
def wittLeviMat (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Mat55 :=
  Matrix.fromBlocks (g : Matrix (Fin 5) (Fin 5) ℝ) 0 0
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ

/-- Orthonormal-frame realization `W * diag(g, (g⁻¹)ᵀ) * W⁻¹` of the para-Kähler Levi action. -/
def splitLeviMat (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Mat55 :=
  wittToOrthonormalMat * wittLeviMat g * orthonormalToWittMat

theorem wittLeviMat_one : wittLeviMat 1 = (1 : Mat55) := by
  simp [wittLeviMat, Matrix.fromBlocks_one]

theorem wittLeviMat_mul (g h : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    wittLeviMat (g * h) = wittLeviMat g * wittLeviMat h := by
  rw [wittLeviMat, wittLeviMat, wittLeviMat, Matrix.fromBlocks_multiply]
  have hinv :
      (((g * h)⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ =
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ *
          ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ := by
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
  simp only [Units.val_mul, hinv, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem splitLeviMat_one : splitLeviMat 1 = (1 : Mat55) := by
  rw [splitLeviMat, wittLeviMat_one, mul_one, wittToOrthonormalMat_mul_orthonormalToWittMat]

theorem splitLeviMat_mul (g h : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    splitLeviMat (g * h) = splitLeviMat g * splitLeviMat h := by
  rw [splitLeviMat, splitLeviMat, splitLeviMat, wittLeviMat_mul]
  calc
    wittToOrthonormalMat * (wittLeviMat g * wittLeviMat h) * orthonormalToWittMat
        = wittToOrthonormalMat * wittLeviMat g *
            (orthonormalToWittMat * wittToOrthonormalMat) * wittLeviMat h *
            orthonormalToWittMat := by
          rw [orthonormalToWittMat_mul_wittToOrthonormalMat]
          noncomm_ring
    _ = (wittToOrthonormalMat * wittLeviMat g * orthonormalToWittMat) *
          (wittToOrthonormalMat * wittLeviMat h * orthonormalToWittMat) := by
          noncomm_ring

theorem wittLeviMat_metric (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    (wittLeviMat g)ᵀ * wittMetric * wittLeviMat g = wittMetric := by
  have hg1 : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) *
      (g : Matrix (Fin 5) (Fin 5) ℝ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hg2 : (g : Matrix (Fin 5) (Fin 5) ℝ)ᵀ *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hg1, Matrix.transpose_one]
  rw [wittLeviMat, wittMetric, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.transpose_transpose, Matrix.mul_one]
  rw [hg1, hg2]

theorem splitLeviMat_metric (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    (splitLeviMat g)ᵀ * splitMetric * splitLeviMat g = splitMetric := by
  rw [splitLeviMat, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [mul_assoc]
  calc
    orthonormalToWittMatᵀ * ((wittLeviMat g)ᵀ * (wittToOrthonormalMatᵀ *
        (splitMetric * (wittToOrthonormalMat * (wittLeviMat g * orthonormalToWittMat)))))
        = orthonormalToWittMatᵀ *
            ((wittLeviMat g)ᵀ * (wittToOrthonormalMatᵀ * splitMetric * wittToOrthonormalMat) *
              wittLeviMat g) * orthonormalToWittMat := by noncomm_ring
    _ = orthonormalToWittMatᵀ * ((wittLeviMat g)ᵀ * wittMetric * wittLeviMat g) *
          orthonormalToWittMat := by rw [wittToOrthonormalMat_metric]
    _ = orthonormalToWittMatᵀ * wittMetric * orthonormalToWittMat := by rw [wittLeviMat_metric]
    _ = splitMetric := orthonormalToWittMat_metric

/-- Group embedding `GL(5, ℝ) →* O(5, 5)` realizing the para-Kähler Levi subgroup. -/
def gl5ParaKahlerLeviHom : Matrix.GeneralLinearGroup (Fin 5) ℝ →* OrthogonalGroup55 where
  toFun g :=
    let gl : GL10 := ⟨mat55EquivO55Matrix (splitLeviMat g),
      mat55EquivO55Matrix (splitLeviMat g⁻¹),
      by rw [← map_mul, ← splitLeviMat_mul, mul_inv_cancel, splitLeviMat_one, map_one],
      by rw [← map_mul, ← splitLeviMat_mul, inv_mul_cancel, splitLeviMat_one, map_one]⟩
    ⟨gl, (mem_OrthogonalGroup55_iff_splitMetric gl).mpr (by
      have hgl : gl10ToSplitMat gl = splitLeviMat g := by
        change mat55EquivO55Matrix.symm (mat55EquivO55Matrix (splitLeviMat g)) = splitLeviMat g
        simp
      rw [hgl]
      exact splitLeviMat_metric g)⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change mat55EquivO55Matrix (splitLeviMat 1) = 1
    rw [splitLeviMat_one, map_one]
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change mat55EquivO55Matrix (splitLeviMat (g * h)) =
      mat55EquivO55Matrix (splitLeviMat g) * mat55EquivO55Matrix (splitLeviMat h)
    rw [splitLeviMat_mul, map_mul]

/-- The `GL(5, ℝ)` para-Kähler Levi subgroup inside `O(5, 5)`. -/
def GL5_paraKahler_Levi : Subgroup OrthogonalGroup55 :=
  gl5ParaKahlerLeviHom.range

theorem gl10ToSplitMat_gl5ParaKahlerLeviHom (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    gl10ToSplitMat (gl5ParaKahlerLeviHom g).1 = splitLeviMat g := by
  change mat55EquivO55Matrix.symm (mat55EquivO55Matrix (splitLeviMat g)) = splitLeviMat g
  simp

theorem splitLeviMat_blocks (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    splitLeviMat g = Matrix.fromBlocks
      ((1 / 2 : ℝ) • ((g : Matrix (Fin 5) (Fin 5) ℝ) +
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ))
      ((1 / 2 : ℝ) • ((g : Matrix (Fin 5) (Fin 5) ℝ) -
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ))
      ((1 / 2 : ℝ) • ((g : Matrix (Fin 5) (Fin 5) ℝ) -
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ))
      ((1 / 2 : ℝ) • ((g : Matrix (Fin 5) (Fin 5) ℝ) +
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ)) := by
  rw [splitLeviMat, wittLeviMat, wittToOrthonormalMat, orthonormalToWittMat,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply] <;> ring

theorem block11_gl5ParaKahlerLeviHom (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    block11 (gl5ParaKahlerLeviHom g) =
      (1 / 2 : ℝ) • ((g : Matrix (Fin 5) (Fin 5) ℝ) +
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ) := by
  rw [block11, gl10ToSplitMat_gl5ParaKahlerLeviHom, splitLeviMat_blocks]
  simp

theorem block22_gl5ParaKahlerLeviHom (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    block22 (gl5ParaKahlerLeviHom g) =
      (1 / 2 : ℝ) • ((g : Matrix (Fin 5) (Fin 5) ℝ) +
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ) := by
  rw [block22, gl10ToSplitMat_gl5ParaKahlerLeviHom, splitLeviMat_blocks]
  simp

theorem block12_gl5ParaKahlerLeviHom (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    block12 (gl5ParaKahlerLeviHom g) =
      (1 / 2 : ℝ) • ((g : Matrix (Fin 5) (Fin 5) ℝ) -
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ) := by
  rw [block12, gl10ToSplitMat_gl5ParaKahlerLeviHom, splitLeviMat_blocks]
  simp

theorem gl5ParaKahlerLeviHom_injective : Function.Injective gl5ParaKahlerLeviHom := by
  intro g h hgh
  have h1 : block11 (gl5ParaKahlerLeviHom g) = block11 (gl5ParaKahlerLeviHom h) :=
    congrArg block11 hgh
  have h2 : block12 (gl5ParaKahlerLeviHom g) = block12 (gl5ParaKahlerLeviHom h) :=
    congrArg block12 hgh
  rw [block11_gl5ParaKahlerLeviHom, block11_gl5ParaKahlerLeviHom] at h1
  rw [block12_gl5ParaKahlerLeviHom, block12_gl5ParaKahlerLeviHom] at h2
  have hsum := congrArg₂ (· + ·) h1 h2
  apply Units.ext
  ext i j
  have hij := congrFun (congrFun hsum i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hij
  linarith

/-- Group isomorphism `GL(5, ℝ) ≃* GL5_paraKahler_Levi`. -/
def GL5_paraKahler_Levi_mulEquiv :
    Matrix.GeneralLinearGroup (Fin 5) ℝ ≃* GL5_paraKahler_Levi :=
  rangeMulEquiv gl5ParaKahlerLeviHom gl5ParaKahlerLeviHom_injective

private theorem det_half_add_invTranspose_aux {n : ℕ}
    (G Gi : Matrix (Fin n) (Fin n) ℝ) (hGiG : Gi * G = 1) :
    ∃ c : ℝ, 0 < c ∧ ((1 / 2 : ℝ) • (G + Giᵀ)).det = c * G.det := by
  have hfac : G + Giᵀ = (1 + Giᵀ * Gi) * G := by
    calc
      G + Giᵀ = 1 * G + Giᵀ * (Gi * G) := by rw [one_mul, hGiG, mul_one]
      _ = (1 + Giᵀ * Gi) * G := by noncomm_ring
  have hPos : (1 + Giᵀ * Gi).PosDef := by
    refine Matrix.PosDef.add_posSemidef Matrix.PosDef.one ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Gi
  have hc : 0 < (1 / 2 : ℝ) ^ n * (1 + Giᵀ * Gi).det :=
    mul_pos (by positivity) hPos.det_pos
  refine ⟨(1 / 2 : ℝ) ^ n * (1 + Giᵀ * Gi).det, hc, ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin, hfac, Matrix.det_mul, mul_assoc]

private theorem det_half_add_invTranspose_pos_mul_det
    (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ((1 / 2 : ℝ) • ((g : Matrix (Fin 5) (Fin 5) ℝ) +
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ)).det =
        c * (g : Matrix (Fin 5) (Fin 5) ℝ).det :=
  det_half_add_invTranspose_aux (g : Matrix (Fin 5) (Fin 5) ℝ)
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)
    (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])

theorem detPlus55_gl5ParaKahlerLevi (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    detPlus55 (gl5ParaKahlerLeviHom g) = signUnit (g : Matrix (Fin 5) (Fin 5) ℝ).det := by
  change signUnit (block11 (gl5ParaKahlerLeviHom g)).det = _
  rw [block11_gl5ParaKahlerLeviHom]
  obtain ⟨c, hc, hdet⟩ := det_half_add_invTranspose_pos_mul_det g
  rw [hdet, signUnit_mul (ne_of_gt hc) (Matrix.GeneralLinearGroup.det_ne_zero g),
    signUnit_pos hc, one_mul]

theorem detMinus55_gl5ParaKahlerLevi (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    detMinus55 (gl5ParaKahlerLeviHom g) = signUnit (g : Matrix (Fin 5) (Fin 5) ℝ).det := by
  change signUnit (block22 (gl5ParaKahlerLeviHom g)).det = _
  rw [block22_gl5ParaKahlerLeviHom]
  obtain ⟨c, hc, hdet⟩ := det_half_add_invTranspose_pos_mul_det g
  rw [hdet, signUnit_mul (ne_of_gt hc) (Matrix.GeneralLinearGroup.det_ne_zero g),
    signUnit_pos hc, one_mul]

theorem GL5_paraKahler_Levi_le_specialOrthogonal55 :
    GL5_paraKahler_Levi ≤ specialOrthogonal55 := by
  rintro h ⟨g, rfl⟩
  rw [mem_specialOrthogonal55_iff_detPlus_eq_detMinus,
    detPlus55_gl5ParaKahlerLevi, detMinus55_gl5ParaKahlerLevi]

theorem gl5ParaKahlerLeviHom_mem_SO0_iff (g : Matrix.GeneralLinearGroup (Fin 5) ℝ) :
    gl5ParaKahlerLeviHom g ∈ SO0_55 ↔ 0 < (g : Matrix (Fin 5) (Fin 5) ℝ).det := by
  change componentPair55 (gl5ParaKahlerLeviHom g) = 1 ↔ _
  simp only [componentPair55, MonoidHom.prod_apply, Prod.ext_iff]
  change (detPlus55 (gl5ParaKahlerLeviHom g) = 1 ∧
    detMinus55 (gl5ParaKahlerLeviHom g) = 1) ↔ _
  rw [detPlus55_gl5ParaKahlerLevi, detMinus55_gl5ParaKahlerLevi, and_self]
  have hne : (g : Matrix (Fin 5) (Fin 5) ℝ).det ≠ 0 :=
    Matrix.GeneralLinearGroup.det_ne_zero g
  generalize (g : Matrix (Fin 5) (Fin 5) ℝ).det = d at hne ⊢
  constructor
  · intro h
    by_contra hle
    have hlt : d < 0 := lt_of_le_of_ne (not_lt.mp hle) hne
    rw [signUnit_neg hlt] at h
    exact absurd h (by decide)
  · intro hpos
    exact signUnit_pos hpos

/-- Positive Witt isotropic `5`-plane `V_+ = { v ∈ V55 | paraKahlerK v = v }`. -/
def wittVPlus : Submodule ℝ V55 where
  carrier := { v : V55 | paraKahlerK v = v }
  zero_mem' := map_zero _
  add_mem' hx hy := by
    change paraKahlerK (_ + _) = _ + _
    rw [map_add, hx, hy]
  smul_mem' c _ hx := by
    change paraKahlerK (_ • _) = _ • _
    rw [map_smul, hx]

/-- Negative Witt isotropic `5`-plane `V_- = { v ∈ V55 | paraKahlerK v = -v }`. -/
def wittVMinus : Submodule ℝ V55 where
  carrier := { v : V55 | paraKahlerK v = -v }
  zero_mem' := by simp
  add_mem' hx hy := by
    change paraKahlerK (_ + _) = -(_ + _)
    rw [map_add, hx, hy, neg_add]
  smul_mem' c _ hx := by
    change paraKahlerK (_ • _) = -(_ • _)
    rw [map_smul, hx, smul_neg]

theorem wittVPlus_isCompl_wittVMinus : IsCompl wittVPlus wittVMinus := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    have h1 : paraKahlerK v = v := hv1
    have h2 : paraKahlerK v = -v := hv2
    rw [Submodule.mem_bot]
    apply Prod.ext <;> ext i
    · have hi := congrFun (congrArg Prod.fst (h1.symm.trans h2)) i
      simp only [Prod.fst_neg, Pi.neg_apply] at hi
      change v.1 i = 0
      linarith
    · have hi := congrFun (congrArg Prod.snd (h1.symm.trans h2)) i
      simp only [Prod.snd_neg, Pi.neg_apply] at hi
      change v.2 i = 0
      linarith
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v = (1 / 2 : ℝ) • (v + paraKahlerK v) + (1 / 2 : ℝ) • (v - paraKahlerK v) := by
      apply Prod.ext <;> ext i <;> simp <;> ring
    rw [hv]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ ?_))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_))
    · change paraKahlerK (v + paraKahlerK v) = v + paraKahlerK v
      have hK2 : paraKahlerK (paraKahlerK v) = v := by
        simpa using congrArg (fun f : V55 →ₗ[ℝ] V55 => f v) paraKahlerK_sq
      rw [map_add, hK2, add_comm]
    · change paraKahlerK (v - paraKahlerK v) = -(v - paraKahlerK v)
      have hK2 : paraKahlerK (paraKahlerK v) = v := by
        simpa using congrArg (fun f : V55 →ₗ[ℝ] V55 => f v) paraKahlerK_sq
      rw [map_sub, hK2]
      abel

theorem wittPlusV55_mem_wittVPlus (i : Fin 5) : wittPlusV55 i ∈ wittVPlus := by
  change paraKahlerK (wittPlusV55 i) = wittPlusV55 i
  apply Prod.ext <;> ext j <;> simp [wittPlusV55, n_pair, e_pos, f_neg, paraKahlerK]

theorem wittMinusV55_mem_wittVMinus (i : Fin 5) : wittMinusV55 i ∈ wittVMinus := by
  change paraKahlerK (wittMinusV55 i) = -wittMinusV55 i
  apply Prod.ext <;> ext j <;> simp [wittMinusV55, nbar_pair, e_pos, f_neg, paraKahlerK]

theorem wittVPlus_isotropic {v : V55} (hv : v ∈ wittVPlus) : Q55 v = 0 := by
  have h1 := paraKahlerK_anti_isometry v
  have h2 : paraKahlerK v = v := hv
  rw [h2] at h1
  linarith

theorem wittVMinus_isotropic {v : V55} (hv : v ∈ wittVMinus) : Q55 v = 0 := by
  have h1 := paraKahlerK_anti_isometry v
  have h2 : paraKahlerK v = -v := hv
  rw [h2, QuadraticMap.map_neg] at h1
  linarith

private theorem v55EquivSplitVec_paraKahlerK (v : V55) :
    v55EquivSplitVec (paraKahlerK v) = wittMetric *ᵥ v55EquivSplitVec v := by
  ext s
  rcases s with i | i <;>
    simp [v55EquivSplitVec, paraKahlerK, wittMetric, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]

private theorem v55EquivSplitVec_gl10ToLinearEquiv55 (h : GL10) (v : V55) :
    v55EquivSplitVec (gl10ToLinearEquiv55 h v) = gl10ToSplitMat h *ᵥ v55EquivSplitVec v := by
  have h10 : v55EquivFin10 (gl10ToLinearEquiv55 h v) = (h : O55Matrix) *ᵥ v55EquivFin10 v := by
    simp [gl10ToLinearEquiv55]
  have hv_eq : v55EquivFin10 v = splitVecEquivFin10 (v55EquivSplitVec v) := rfl
  have hsplit : splitVecEquivFin10 (v55EquivSplitVec (gl10ToLinearEquiv55 h v)) =
      splitVecEquivFin10 (gl10ToSplitMat h *ᵥ v55EquivSplitVec v) := by
    calc
      splitVecEquivFin10 (v55EquivSplitVec (gl10ToLinearEquiv55 h v))
          = v55EquivFin10 (gl10ToLinearEquiv55 h v) := rfl
      _ = (h : O55Matrix) *ᵥ v55EquivFin10 v := h10
      _ = mat55EquivO55Matrix (gl10ToSplitMat h) *ᵥ splitVecEquivFin10 (v55EquivSplitVec v) := by
            rw [hv_eq]
            simp [gl10ToSplitMat]
      _ = splitVecEquivFin10 (gl10ToSplitMat h *ᵥ v55EquivSplitVec v) :=
            mat55EquivO55Matrix_mulVec (gl10ToSplitMat h) (v55EquivSplitVec v)
  exact splitVecEquivFin10.injective hsplit

private theorem wittMetric_mul_wittToOrthonormalMat :
    wittMetric * wittToOrthonormalMat = wittToOrthonormalMat * splitMetric := by
  rw [wittMetric, wittToOrthonormalMat, splitMetric, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [Matrix.mul_neg]

private theorem orthonormalToWittMat_mul_wittMetric :
    orthonormalToWittMat * wittMetric = splitMetric * orthonormalToWittMat := by
  rw [orthonormalToWittMat, wittMetric, splitMetric, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]

theorem gl5ParaKahlerLevi_commutes_paraKahlerK (g : Matrix.GeneralLinearGroup (Fin 5) ℝ)
    (v : V55) :
    gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 (paraKahlerK v) =
      paraKahlerK (gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 v) := by
  apply v55EquivSplitVec.injective
  rw [v55EquivSplitVec_gl10ToLinearEquiv55, v55EquivSplitVec_paraKahlerK,
    v55EquivSplitVec_paraKahlerK, v55EquivSplitVec_gl10ToLinearEquiv55,
    gl10ToSplitMat_gl5ParaKahlerLeviHom, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [splitLeviMat]
  have hcomm_witt : wittLeviMat g * splitMetric = splitMetric * wittLeviMat g := by
    rw [wittLeviMat, splitMetric, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  calc
    (wittToOrthonormalMat * wittLeviMat g * orthonormalToWittMat) * wittMetric
        = wittToOrthonormalMat * wittLeviMat g * (orthonormalToWittMat * wittMetric) := by
          noncomm_ring
    _ = wittToOrthonormalMat * (wittLeviMat g * splitMetric) * orthonormalToWittMat := by
          rw [orthonormalToWittMat_mul_wittMetric]
          noncomm_ring
    _ = wittToOrthonormalMat * (splitMetric * wittLeviMat g) * orthonormalToWittMat := by
          rw [hcomm_witt]
    _ = (wittToOrthonormalMat * splitMetric) * wittLeviMat g * orthonormalToWittMat := by
          noncomm_ring
    _ = (wittMetric * wittToOrthonormalMat) * wittLeviMat g * orthonormalToWittMat := by
          rw [← wittMetric_mul_wittToOrthonormalMat]
    _ = wittMetric * (wittToOrthonormalMat * wittLeviMat g * orthonormalToWittMat) := by
          noncomm_ring

theorem gl5ParaKahlerLevi_preserves_wittVPlus (g : Matrix.GeneralLinearGroup (Fin 5) ℝ)
    {v : V55} (hv : v ∈ wittVPlus) :
    gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 v ∈ wittVPlus := by
  change paraKahlerK (gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 v) =
    gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 v
  rw [← gl5ParaKahlerLevi_commutes_paraKahlerK, show paraKahlerK v = v from hv]

theorem gl5ParaKahlerLevi_preserves_wittVMinus (g : Matrix.GeneralLinearGroup (Fin 5) ℝ)
    {v : V55} (hv : v ∈ wittVMinus) :
    gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 v ∈ wittVMinus := by
  change paraKahlerK (gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 v) =
    -(gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 v)
  rw [← gl5ParaKahlerLevi_commutes_paraKahlerK, show paraKahlerK v = -v from hv, map_neg]

theorem gl5ParaKahlerLevi_preserves_diagonalOmega (g : Matrix.GeneralLinearGroup (Fin 5) ℝ)
    (u v : V55) :
    diagonalOmega
        (gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 u)
        (gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 v) =
      diagonalOmega u v := by
  rw [diagonalOmega_eq_neg_polar_para, diagonalOmega_eq_neg_polar_para,
    ← gl5ParaKahlerLevi_commutes_paraKahlerK]
  have hQ : ∀ w : V55, Q55 (gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 w) = Q55 w :=
    fun w => gl10ToLinearEquiv55_preserves_Q55 (gl5ParaKahlerLeviHom g).2 w
  have hpol : Q55.polarBilin
      (gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 u)
      (gl10ToLinearEquiv55 (gl5ParaKahlerLeviHom g).1 (paraKahlerK v)) =
      Q55.polarBilin u (paraKahlerK v) := by
    change QuadraticMap.polar Q55 _ _ = QuadraticMap.polar Q55 _ _
    rw [QuadraticMap.polar, QuadraticMap.polar, ← map_add, hQ (u + paraKahlerK v), hQ u,
      hQ (paraKahlerK v)]
  rw [hpol]

theorem mem_GL5_paraKahler_Levi_iff (h : OrthogonalGroup55) :
    h ∈ GL5_paraKahler_Levi ↔
      ∀ v : V55, gl10ToLinearEquiv55 h.1 (paraKahlerK v) =
        paraKahlerK (gl10ToLinearEquiv55 h.1 v) := by
  constructor
  · rintro ⟨g, rfl⟩ v
    exact gl5ParaKahlerLevi_commutes_paraKahlerK g v
  · intro hcomm
    let M : Mat55 := orthonormalToWittMat * gl10ToSplitMat h.1 * wittToOrthonormalMat
    have hSplitComm : gl10ToSplitMat h.1 * wittMetric = wittMetric * gl10ToSplitMat h.1 := by
      ext s t
      have hv := congrFun (congrArg v55EquivSplitVec
        (hcomm (v55EquivSplitVec.symm (Pi.single t (1 : ℝ))))) s
      rw [v55EquivSplitVec_gl10ToLinearEquiv55, v55EquivSplitVec_paraKahlerK,
        v55EquivSplitVec_paraKahlerK, v55EquivSplitVec_gl10ToLinearEquiv55,
        v55EquivSplitVec.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hv
      simpa [Matrix.mulVec_single] using hv
    have hMcomm : M * splitMetric = splitMetric * M := by
      calc
        M * splitMetric
            = orthonormalToWittMat * gl10ToSplitMat h.1 *
                (wittToOrthonormalMat * splitMetric) := by
              dsimp [M]
              noncomm_ring
        _ = orthonormalToWittMat * (gl10ToSplitMat h.1 * wittMetric) *
              wittToOrthonormalMat := by
              rw [← wittMetric_mul_wittToOrthonormalMat]
              noncomm_ring
        _ = orthonormalToWittMat * (wittMetric * gl10ToSplitMat h.1) *
              wittToOrthonormalMat := by rw [hSplitComm]
        _ = (orthonormalToWittMat * wittMetric) * gl10ToSplitMat h.1 *
              wittToOrthonormalMat := by noncomm_ring
        _ = (splitMetric * orthonormalToWittMat) * gl10ToSplitMat h.1 *
              wittToOrthonormalMat := by rw [orthonormalToWittMat_mul_wittMetric]
        _ = splitMetric * M := by
              dsimp [M]
              noncomm_ring
    have hM12 : M.toBlocks₁₂ = 0 := by
      ext i j
      have hij := congrArg (fun X : Mat55 => X (.inl i) (.inr j)) hMcomm
      simp [splitMetric, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
        Matrix.one_apply] at hij
      change M (.inl i) (.inr j) = 0
      linarith
    have hM21 : M.toBlocks₂₁ = 0 := by
      ext i j
      have hij := congrArg (fun X : Mat55 => X (.inr i) (.inl j)) hMcomm
      simp [splitMetric, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
        Matrix.one_apply] at hij
      change M (.inr i) (.inl j) = 0
      linarith
    have hMorth : Mᵀ * wittMetric * M = wittMetric := by
      have hG : (gl10ToSplitMat h.1)ᵀ * splitMetric * gl10ToSplitMat h.1 = splitMetric :=
        splitMat_transpose_metric_self h
      calc
        Mᵀ * wittMetric * M
            = wittToOrthonormalMatᵀ * (gl10ToSplitMat h.1)ᵀ *
                (orthonormalToWittMatᵀ * wittMetric * orthonormalToWittMat) *
                gl10ToSplitMat h.1 * wittToOrthonormalMat := by
              dsimp [M]
              rw [Matrix.transpose_mul, Matrix.transpose_mul]
              noncomm_ring
        _ = wittToOrthonormalMatᵀ *
              ((gl10ToSplitMat h.1)ᵀ * splitMetric * gl10ToSplitMat h.1) *
              wittToOrthonormalMat := by
              rw [orthonormalToWittMat_metric]
              noncomm_ring
        _ = wittToOrthonormalMatᵀ * splitMetric * wittToOrthonormalMat := by rw [hG]
        _ = wittMetric := wittToOrthonormalMat_metric
    have hMorth' : M * wittMetric * Mᵀ = wittMetric := by
      have hG : gl10ToSplitMat h.1 * splitMetric * (gl10ToSplitMat h.1)ᵀ = splitMetric :=
        splitMat_self_metric_transpose h
      have hW_orth : wittToOrthonormalMat * wittMetric * wittToOrthonormalMatᵀ = splitMetric := by
        rw [wittToOrthonormalMat, wittMetric, splitMetric, Matrix.fromBlocks_transpose,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        ext s t
        rcases s with i | i <;> rcases t with j | j <;>
          simp [Matrix.fromBlocks, Matrix.one_apply] <;> split_ifs <;> norm_num
      have hO_orth : orthonormalToWittMat * splitMetric * orthonormalToWittMatᵀ = wittMetric := by
        rw [orthonormalToWittMat, splitMetric, wittMetric, Matrix.fromBlocks_transpose,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        ext s t
        rcases s with i | i <;> rcases t with j | j <;>
          simp [Matrix.fromBlocks, Matrix.one_apply] <;> split_ifs <;> norm_num
      calc
        M * wittMetric * Mᵀ
            = orthonormalToWittMat * gl10ToSplitMat h.1 *
                (wittToOrthonormalMat * wittMetric * wittToOrthonormalMatᵀ) *
                (gl10ToSplitMat h.1)ᵀ * orthonormalToWittMatᵀ := by
              dsimp [M]
              rw [Matrix.transpose_mul, Matrix.transpose_mul]
              noncomm_ring
        _ = orthonormalToWittMat *
              (gl10ToSplitMat h.1 * splitMetric * (gl10ToSplitMat h.1)ᵀ) *
              orthonormalToWittMatᵀ := by
              rw [hW_orth]
              noncomm_ring
        _ = orthonormalToWittMat * splitMetric * orthonormalToWittMatᵀ := by rw [hG]
        _ = wittMetric := hO_orth
    have hDA : M.toBlocks₂₂ᵀ * M.toBlocks₁₁ = 1 := by
      have h21 := congrArg Matrix.toBlocks₂₁ hMorth
      rw [← Matrix.fromBlocks_toBlocks M, hM12, hM21, wittMetric, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h21
      simpa using h21
    have hA_inv : M.toBlocks₁₁ * M.toBlocks₂₂ᵀ = 1 := by
      have h12 := congrArg Matrix.toBlocks₁₂ hMorth'
      rw [← Matrix.fromBlocks_toBlocks M, hM12, hM21, wittMetric, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h12
      simpa using h12
    have hinv_A : M.toBlocks₂₂ᵀ * M.toBlocks₁₁ = 1 := hDA
    let g : Matrix.GeneralLinearGroup (Fin 5) ℝ :=
      ⟨M.toBlocks₁₁, M.toBlocks₂₂ᵀ, hA_inv, hinv_A⟩
    have hg_inv_T :
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)ᵀ =
          M.toBlocks₂₂ := by
      change (M.toBlocks₂₂ᵀ)ᵀ = M.toBlocks₂₂
      simp
    have hMwitt : wittLeviMat g = M := by
      rw [wittLeviMat, hg_inv_T, ← Matrix.fromBlocks_toBlocks M, hM12, hM21]
      rfl
    refine ⟨g, ?_⟩
    apply Subtype.ext
    apply Units.ext
    apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (gl5ParaKahlerLeviHom g).1 = gl10ToSplitMat h.1
    rw [gl10ToSplitMat_gl5ParaKahlerLeviHom, splitLeviMat, hMwitt]
    calc
      wittToOrthonormalMat * (orthonormalToWittMat * gl10ToSplitMat h.1 * wittToOrthonormalMat) *
          orthonormalToWittMat
          = (wittToOrthonormalMat * orthonormalToWittMat) * gl10ToSplitMat h.1 *
              (wittToOrthonormalMat * orthonormalToWittMat) := by noncomm_ring
      _ = gl10ToSplitMat h.1 := by
            rw [wittToOrthonormalMat_mul_orthonormalToWittMat, one_mul, mul_one]

/-! ### 2.3 Block-Orthogonal Subgroups `O(p, q) × O(5 - p, 5 - q) ≤ O(5, 5)` and `O(2, 4) × O(1, 3)` -/

private theorem O55Form_inv_eq (g : OrthogonalGroup55) :
    (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) =
      O55Form (𝕜 := ℝ) * ((g : GL10) : O55Matrix)ᵀ * O55Form (𝕜 := ℝ) := by
  have hg : ((g : GL10) : O55Matrix)ᵀ * O55Form (𝕜 := ℝ) * ((g : GL10) : O55Matrix) =
      O55Form (𝕜 := ℝ) := g.2
  have hmul : ((g : GL10) : O55Matrix) * (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) = 1 := by
    change ((g : GL10) : O55Matrix) * (((g : GL10)⁻¹ : GL10) : O55Matrix) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix)
        = (O55Form (𝕜 := ℝ) * O55Form (𝕜 := ℝ)) *
            (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) := by
          rw [O55Form_mul_self, one_mul]
    _ = O55Form (𝕜 := ℝ) * (((g : GL10) : O55Matrix)ᵀ * O55Form (𝕜 := ℝ) *
          ((g : GL10) : O55Matrix)) * (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) := by
          rw [hg]
    _ = O55Form (𝕜 := ℝ) * ((g : GL10) : O55Matrix)ᵀ * O55Form (𝕜 := ℝ) *
          (((g : GL10) : O55Matrix) * (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix)) := by
          noncomm_ring
    _ = O55Form (𝕜 := ℝ) * ((g : GL10) : O55Matrix)ᵀ * O55Form (𝕜 := ℝ) := by
          rw [hmul, mul_one]

private theorem O55Form_diag_mul_apply (M : O55Matrix) (i j : Fin 10) :
    (O55Form (𝕜 := ℝ) * M * O55Form (𝕜 := ℝ)) i j =
      (if i.val < 5 then (1 : ℝ) else -1) * M i j * (if j.val < 5 then (1 : ℝ) else -1) := by
  simp only [O55Form, Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem O55Form_conj_apply (A : O55Matrix) (i j : Fin 10) :
    (Aᵀ * O55Form (𝕜 := ℝ) * A) i j =
      ∑ x : Fin 10, (if x.val < 5 then (1 : ℝ) else -1) * A x i * A x j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply, O55Form]
  rw [Finset.sum_eq_single x (fun k _ hk => by simp [Matrix.diagonal_apply, hk]) (by simp)]
  simp only [Matrix.transpose_apply, Matrix.diagonal_apply, ↓reduceIte]
  ring

/-- Block-orthogonal product subgroup in `O(5, 5)` preserving `S` and `Sᶜ` in `Fin 10`. -/
def blockOrthogonalProductSubgroup (S : Finset (Fin 10)) : Subgroup OrthogonalGroup55 where
  carrier := { g : OrthogonalGroup55 |
    ∀ i j : Fin 10, ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) →
      ((g : GL10) : O55Matrix) i j = 0 }
  one_mem' := fun i j hij => by
    have hne : i ≠ j := by
      rintro rfl
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 h1
      · exact h1 h2
    change (1 : O55Matrix) i j = 0
    simp [hne]
  mul_mem' := by
    intro g h hg hh i j hij
    change (((g : GL10) : O55Matrix) * ((h : GL10) : O55Matrix)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · by_cases hk : k ∈ S
      · rw [hh k j (Or.inl ⟨hk, hj⟩), mul_zero]
      · rw [hg i k (Or.inl ⟨hi, hk⟩), zero_mul]
    · by_cases hk : k ∈ S
      · rw [hg i k (Or.inr ⟨hi, hk⟩), zero_mul]
      · rw [hh k j (Or.inr ⟨hk, hj⟩), mul_zero]
  inv_mem' := by
    intro g hg i j hij
    have hinv := congrFun (congrFun (O55Form_inv_eq g) i) j
    rw [hinv, O55Form_diag_mul_apply, Matrix.transpose_apply]
    have hij' : (j ∈ S ∧ i ∉ S) ∨ (j ∉ S ∧ i ∈ S) := by
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    rw [hg j i hij', mul_zero, zero_mul]

/-- Individual block-orthogonal factor subgroup acting solely on coordinates in `S`. -/
def blockOrthogonalFactor (S : Finset (Fin 10)) : Subgroup OrthogonalGroup55 where
  carrier := { g : OrthogonalGroup55 |
    ∀ i j : Fin 10, (i ∉ S ∨ j ∉ S) →
      ((g : GL10) : O55Matrix) i j = if i = j then 1 else 0 }
  one_mem' := fun i j _ => by
    change (1 : O55Matrix) i j = if i = j then 1 else 0
    simp [Matrix.one_apply]
  mul_mem' := by
    intro g h hg hh i j hij
    change (((g : GL10) : O55Matrix) * ((h : GL10) : O55Matrix)) i j = if i = j then 1 else 0
    rw [Matrix.mul_apply]
    rcases hij with hi | hj
    · have hsum : ∀ k : Fin 10,
          ((g : GL10) : O55Matrix) i k * ((h : GL10) : O55Matrix) k j =
            if i = k then ((h : GL10) : O55Matrix) k j else 0 := by
        intro k
        rw [hg i k (Or.inl hi)]
        split_ifs <;> simp
      simp_rw [hsum]
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
      simp only [↓reduceIte]
      exact hh i j (Or.inl hi)
    · have hsum : ∀ k : Fin 10,
          ((g : GL10) : O55Matrix) i k * ((h : GL10) : O55Matrix) k j =
            if k = j then ((g : GL10) : O55Matrix) i k else 0 := by
        intro k
        rw [hh k j (Or.inr hj)]
        split_ifs <;> simp
      simp_rw [hsum]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
      simp only [↓reduceIte]
      exact hg i j (Or.inr hj)
  inv_mem' := by
    intro g hg i j hij
    have hinv := congrFun (congrFun (O55Form_inv_eq g) i) j
    rw [hinv, O55Form_diag_mul_apply, Matrix.transpose_apply]
    have hij' : j ∉ S ∨ i ∉ S := hij.symm
    rw [hg j i hij']
    by_cases h : i = j
    · subst h
      split_ifs <;> norm_num
    · have hji : j ≠ i := Ne.symm h
      simp [h, hji]

theorem blockOrthogonalFactor_le_product (S : Finset (Fin 10)) :
    blockOrthogonalFactor S ≤ blockOrthogonalProductSubgroup S := by
  intro g hg i j hij
  have hnot : i ∉ S ∨ j ∉ S := by
    rcases hij with ⟨_, hj⟩ | ⟨hi, _⟩
    · exact Or.inr hj
    · exact Or.inl hi
  have hne : i ≠ j := by
    rintro rfl
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2
  rw [hg i j hnot]
  exact ite_eq_right_iff.mpr (fun h => absurd h hne)

theorem blockOrthogonalFactor_comm (S : Finset (Fin 10))
    {g h : OrthogonalGroup55} (hg : g ∈ blockOrthogonalFactor S)
    (hh : h ∈ blockOrthogonalFactor Sᶜ) :
    g * h = h * g := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change (((g : GL10) : O55Matrix) * ((h : GL10) : O55Matrix)) i j =
    (((h : GL10) : O55Matrix) * ((g : GL10) : O55Matrix)) i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · have hh1 : ∀ k : Fin 10,
        ((g : GL10) : O55Matrix) i k * ((h : GL10) : O55Matrix) k j =
          if k = j then ((g : GL10) : O55Matrix) i j else 0 := by
      intro k
      have hk : k ∉ Sᶜ ∨ j ∉ Sᶜ := Or.inr (Finset.notMem_compl.mpr hj)
      rw [hh k j hk]
      split_ifs with hkj
      · subst hkj; simp
      · simp
    have hh2 : ∀ k : Fin 10,
        ((h : GL10) : O55Matrix) i k * ((g : GL10) : O55Matrix) k j =
          if i = k then ((g : GL10) : O55Matrix) i j else 0 := by
      intro k
      have hk : i ∉ Sᶜ ∨ k ∉ Sᶜ := Or.inl (Finset.notMem_compl.mpr hi)
      rw [hh i k hk]
      split_ifs with hik
      · subst hik; simp
      · simp
    simp_rw [hh1, hh2]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp),
      Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp
  · have hg0 : ∀ k : Fin 10,
        ((g : GL10) : O55Matrix) i k * ((h : GL10) : O55Matrix) k j =
          if i = j then 1 else 0 := by
      intro k
      by_cases hk : k ∈ S
      · have hhk : k ∉ Sᶜ ∨ j ∉ Sᶜ := Or.inl (Finset.notMem_compl.mpr hk)
        rw [hh k j hhk]
        have hne : k ≠ j := fun hkj => hj (hkj ▸ hk)
        have hij : i ≠ j := fun heq => hj (heq ▸ hi)
        simp [hne, hij]
      · rw [hg i k (Or.inr hk)]
        have hik : i ≠ k := fun heq => hk (heq ▸ hi)
        have hij : i ≠ j := fun heq => hj (heq ▸ hi)
        simp [hik, hij]
    have h1 : ∀ k : Fin 10,
        ((g : GL10) : O55Matrix) i k * ((h : GL10) : O55Matrix) k j = 0 := by
      intro k
      have h0 := hg0 k
      have hij : i ≠ j := fun heq => hj (heq ▸ hi)
      simpa [hij] using h0
    have h2 : ∀ k : Fin 10,
        ((h : GL10) : O55Matrix) i k * ((g : GL10) : O55Matrix) k j = 0 := by
      intro k
      by_cases hk : k ∈ S
      · have hik : i ∉ Sᶜ ∨ k ∉ Sᶜ := Or.inl (Finset.notMem_compl.mpr hi)
        rw [hh i k hik]
        by_cases hik' : i = k
        · subst hik'
          rw [hg i j (Or.inr hj)]
          have hij : i ≠ j := fun heq => hj (heq ▸ hi)
          simp [hij]
        · simp [hik']
      · rw [hg k j (Or.inl hk)]
        by_cases hkj' : k = j
        · subst hkj'
          have hik : i ∉ Sᶜ := Finset.notMem_compl.mpr hi
          rw [hh i k (Or.inl hik)]
          have hik' : i ≠ k := fun heq => hk (heq ▸ hi)
          simp [hik']
        · simp [hkj']
    simp_rw [h1, h2]
  · have h1 : ∀ k : Fin 10,
        ((g : GL10) : O55Matrix) i k * ((h : GL10) : O55Matrix) k j = 0 := by
      intro k
      by_cases hk : k ∈ S
      · rw [hg i k (Or.inl hi)]
        have hik : i ≠ k := fun heq => hi (heq ▸ hk)
        simp [hik]
      · have hkj : k ∉ Sᶜ ∨ j ∉ Sᶜ := Or.inr (Finset.notMem_compl.mpr hj)
        rw [hh k j hkj]
        have hkj' : k ≠ j := fun heq => hk (heq ▸ hj)
        simp [hkj']
    have h2 : ∀ k : Fin 10,
        ((h : GL10) : O55Matrix) i k * ((g : GL10) : O55Matrix) k j = 0 := by
      intro k
      by_cases hk : k ∈ S
      · have hik : i ∉ Sᶜ ∨ k ∉ Sᶜ := Or.inr (Finset.notMem_compl.mpr hk)
        rw [hh i k hik]
        have hik' : i ≠ k := fun heq => hi (heq ▸ hk)
        simp [hik']
      · rw [hg k j (Or.inl hk)]
        have hkj : k ≠ j := fun heq => hk (heq ▸ hj)
        simp [hkj]
    simp_rw [h1, h2]
  · have hh1 : ∀ k : Fin 10,
        ((g : GL10) : O55Matrix) i k * ((h : GL10) : O55Matrix) k j =
          if i = k then ((h : GL10) : O55Matrix) i j else 0 := by
      intro k
      rw [hg i k (Or.inl hi)]
      split_ifs with hik
      · subst hik; simp
      · simp
    have hh2 : ∀ k : Fin 10,
        ((h : GL10) : O55Matrix) i k * ((g : GL10) : O55Matrix) k j =
          if k = j then ((h : GL10) : O55Matrix) i j else 0 := by
      intro k
      rw [hg k j (Or.inr hj)]
      split_ifs with hkj
      · subst hkj; simp
      · simp
    simp_rw [hh1, hh2]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp),
      Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp

theorem blockOrthogonalFactor_disjoint (S : Finset (Fin 10)) :
    Disjoint (blockOrthogonalFactor S) (blockOrthogonalFactor Sᶜ) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro g ⟨hg1, hg2⟩
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Units.ext
  ext i j
  by_cases hi : i ∈ S
  · exact hg2 i j (Or.inl (Finset.notMem_compl.mpr hi))
  · exact hg1 i j (Or.inl hi)

private theorem blockOrthogonalFactor_mem_O55Form_restrict
    (S : Finset (Fin 10)) {g : OrthogonalGroup55} (hg : g ∈ blockOrthogonalProductSubgroup S) :
    ∃ (gS : blockOrthogonalFactor S) (gSc : blockOrthogonalFactor Sᶜ),
      gS.1 * gSc.1 = g := by
  let M1 : O55Matrix := fun i j =>
    if i ∈ S ∧ j ∈ S then ((g : GL10) : O55Matrix) i j else if i = j then 1 else 0
  let M1i : O55Matrix := fun i j =>
    if i ∈ S ∧ j ∈ S then (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) i j
    else if i = j then 1 else 0
  let M2 : O55Matrix := fun i j =>
    if i ∉ S ∧ j ∉ S then ((g : GL10) : O55Matrix) i j else if i = j then 1 else 0
  let M2i : O55Matrix := fun i j =>
    if i ∉ S ∧ j ∉ S then (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) i j
    else if i = j then 1 else 0
  have hgi_mem : g⁻¹ ∈ blockOrthogonalProductSubgroup S :=
    (blockOrthogonalProductSubgroup S).inv_mem hg
  have hM1_mul : M1 * M1i = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hsum : ∀ k : Fin 10, M1 i k * M1i k j =
          ((g : GL10) : O55Matrix) i k * (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) k j := by
        intro k
        by_cases hk : k ∈ S
        · simp [M1, M1i, hi, hj, hk]
        · rw [hg i k (Or.inl ⟨hi, hk⟩)]
          have hne : i ≠ k := fun heq => hk (heq ▸ hi)
          simp [M1, M1i, hi, hj, hk, hne]
      simp_rw [hsum, ← Matrix.mul_apply]
      change (((g : GL10) * (g : GL10)⁻¹ : GL10) : O55Matrix) i j = if i = j then 1 else 0
      simp [Matrix.one_apply]
    · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
      have h0 : ∀ k : Fin 10, M1 i k * M1i k j = 0 := by
        intro k
        by_cases hk : k ∈ S
        · have hkj : k ≠ j := fun heq => hj (heq ▸ hk)
          simp [M1, M1i, hi, hj, hk, hkj]
        · have hik : i ≠ k := fun heq => hk (heq ▸ hi)
          simp [M1, M1i, hi, hj, hk, hik]
      simp [h0, hne]
    · have hne : i ≠ j := fun heq => hi (heq ▸ hj)
      have h0 : ∀ k : Fin 10, M1 i k * M1i k j = 0 := by
        intro k
        by_cases hk : k ∈ S
        · have hik : i ≠ k := fun heq => hi (heq ▸ hk)
          simp [M1, M1i, hi, hj, hk, hik]
        · have hkj : k ≠ j := fun heq => hk (heq ▸ hj)
          simp [M1, M1i, hi, hj, hk, hkj]
      simp [h0, hne]
    · have hsum : ∀ k : Fin 10, M1 i k * M1i k j = if i = k ∧ k = j then 1 else 0 := by
        intro k
        simp [M1, M1i, hi, hj]
        split_ifs <;> simp_all
      simp_rw [hsum]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp
      · have h0 : ∀ k : Fin 10, (if i = k ∧ k = j then (1 : ℝ) else 0) = 0 := by
          intro k
          split_ifs with h
          · exact False.elim (hij (h.1.trans h.2))
          · rfl
        simp [h0, hij]
  have hM1i_mul : M1i * M1 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hsum : ∀ k : Fin 10, M1i i k * M1 k j =
          (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) i k * ((g : GL10) : O55Matrix) k j := by
        intro k
        by_cases hk : k ∈ S
        · simp [M1, M1i, hi, hj, hk]
        · rw [hgi_mem i k (Or.inl ⟨hi, hk⟩)]
          have hne : i ≠ k := fun heq => hk (heq ▸ hi)
          simp [M1, M1i, hi, hj, hk, hne]
      simp_rw [hsum, ← Matrix.mul_apply]
      change (((g : GL10)⁻¹ * (g : GL10) : GL10) : O55Matrix) i j = if i = j then 1 else 0
      simp [Matrix.one_apply]
    · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
      have h0 : ∀ k : Fin 10, M1i i k * M1 k j = 0 := by
        intro k
        by_cases hk : k ∈ S
        · have hkj : k ≠ j := fun heq => hj (heq ▸ hk)
          simp [M1, M1i, hi, hj, hk, hkj]
        · have hik : i ≠ k := fun heq => hk (heq ▸ hi)
          simp [M1, M1i, hi, hj, hk, hik]
      simp [h0, hne]
    · have hne : i ≠ j := fun heq => hi (heq ▸ hj)
      have h0 : ∀ k : Fin 10, M1i i k * M1 k j = 0 := by
        intro k
        by_cases hk : k ∈ S
        · have hik : i ≠ k := fun heq => hi (heq ▸ hk)
          simp [M1, M1i, hi, hj, hk, hik]
        · have hkj : k ≠ j := fun heq => hk (heq ▸ hj)
          simp [M1, M1i, hi, hj, hk, hkj]
      simp [h0, hne]
    · have hsum : ∀ k : Fin 10, M1i i k * M1 k j = if i = k ∧ k = j then 1 else 0 := by
        intro k
        simp [M1, M1i, hi, hj]
        split_ifs <;> simp_all
      simp_rw [hsum]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp
      · have h0 : ∀ k : Fin 10, (if i = k ∧ k = j then (1 : ℝ) else 0) = 0 := by
          intro k
          split_ifs with h
          · exact False.elim (hij (h.1.trans h.2))
          · rfl
        simp [h0, hij]
  have hM2_mul : M2 * M2i = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hsum : ∀ k : Fin 10, M2 i k * M2i k j = if i = k ∧ k = j then 1 else 0 := by
        intro k
        simp [M2, M2i, hi, hj]
        split_ifs <;> simp_all
      simp_rw [hsum]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp
      · have h0 : ∀ k : Fin 10, (if i = k ∧ k = j then (1 : ℝ) else 0) = 0 := by
          intro k
          split_ifs with h
          · exact False.elim (hij (h.1.trans h.2))
          · rfl
        simp [h0, hij]
    · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
      have h0 : ∀ k : Fin 10, M2 i k * M2i k j = 0 := by
        intro k
        by_cases hk : k ∈ S
        · have hkj : k ≠ j := fun heq => hj (heq ▸ hk)
          simp [M2, M2i, hi, hj, hk, hkj]
        · have hik : i ≠ k := fun heq => hk (heq ▸ hi)
          simp [M2, M2i, hi, hj, hk, hik]
      simp [h0, hne]
    · have hne : i ≠ j := fun heq => hi (heq ▸ hj)
      have h0 : ∀ k : Fin 10, M2 i k * M2i k j = 0 := by
        intro k
        by_cases hk : k ∈ S
        · have hik : i ≠ k := fun heq => hi (heq ▸ hk)
          simp [M2, M2i, hi, hj, hk, hik]
        · have hkj : k ≠ j := fun heq => hk (heq ▸ hj)
          simp [M2, M2i, hi, hj, hk, hkj]
      simp [h0, hne]
    · have hsum : ∀ k : Fin 10, M2 i k * M2i k j =
          ((g : GL10) : O55Matrix) i k * (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) k j := by
        intro k
        by_cases hk : k ∈ S
        · rw [hg i k (Or.inr ⟨hi, hk⟩)]
          have hne : i ≠ k := fun heq => hi (heq ▸ hk)
          simp [M2, M2i, hi, hj, hk, hne]
        · simp [M2, M2i, hi, hj, hk]
      simp_rw [hsum, ← Matrix.mul_apply]
      change (((g : GL10) * (g : GL10)⁻¹ : GL10) : O55Matrix) i j = if i = j then 1 else 0
      simp [Matrix.one_apply]
  have hM2i_mul : M2i * M2 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hsum : ∀ k : Fin 10, M2i i k * M2 k j = if i = k ∧ k = j then 1 else 0 := by
        intro k
        simp [M2, M2i, hi, hj]
        split_ifs <;> simp_all
      simp_rw [hsum]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp
      · have h0 : ∀ k : Fin 10, (if i = k ∧ k = j then (1 : ℝ) else 0) = 0 := by
          intro k
          split_ifs with h
          · exact False.elim (hij (h.1.trans h.2))
          · rfl
        simp [h0, hij]
    · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
      have h0 : ∀ k : Fin 10, M2i i k * M2 k j = 0 := by
        intro k
        by_cases hk : k ∈ S
        · have hkj : k ≠ j := fun heq => hj (heq ▸ hk)
          simp [M2, M2i, hi, hj, hk, hkj]
        · have hik : i ≠ k := fun heq => hk (heq ▸ hi)
          simp [M2, M2i, hi, hj, hk, hik]
      simp [h0, hne]
    · have hne : i ≠ j := fun heq => hi (heq ▸ hj)
      have h0 : ∀ k : Fin 10, M2i i k * M2 k j = 0 := by
        intro k
        by_cases hk : k ∈ S
        · have hik : i ≠ k := fun heq => hi (heq ▸ hk)
          simp [M2, M2i, hi, hj, hk, hik]
        · have hkj : k ≠ j := fun heq => hk (heq ▸ hj)
          simp [M2, M2i, hi, hj, hk, hkj]
      simp [h0, hne]
    · have hsum : ∀ k : Fin 10, M2i i k * M2 k j =
          (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) i k * ((g : GL10) : O55Matrix) k j := by
        intro k
        by_cases hk : k ∈ S
        · rw [hgi_mem i k (Or.inr ⟨hi, hk⟩)]
          have hne : i ≠ k := fun heq => hi (heq ▸ hk)
          simp [M2, M2i, hi, hj, hk, hne]
        · simp [M2, M2i, hi, hj, hk]
      simp_rw [hsum, ← Matrix.mul_apply]
      change (((g : GL10)⁻¹ * (g : GL10) : GL10) : O55Matrix) i j = if i = j then 1 else 0
      simp [Matrix.one_apply]
  have hM1_orth : M1ᵀ * O55Form (𝕜 := ℝ) * M1 = O55Form (𝕜 := ℝ) := by
    have hg_orth : ((g : GL10) : O55Matrix)ᵀ * O55Form (𝕜 := ℝ) * ((g : GL10) : O55Matrix) =
        O55Form (𝕜 := ℝ) := g.2
    ext i j
    have hij := congrFun (congrFun hg_orth i) j
    rw [O55Form_conj_apply] at hij ⊢
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hsum : ∀ x : Fin 10,
          (if x.val < 5 then (1 : ℝ) else -1) * M1 x i * M1 x j =
          (if x.val < 5 then (1 : ℝ) else -1) *
            ((g : GL10) : O55Matrix) x i * ((g : GL10) : O55Matrix) x j := by
        intro x
        by_cases hx : x ∈ S
        · simp [M1, hi, hj, hx]
        · rw [hg x i (Or.inr ⟨hx, hi⟩), hg x j (Or.inr ⟨hx, hj⟩)]
          have hxi : x ≠ i := fun heq => hx (heq ▸ hi)
          have hxj : x ≠ j := fun heq => hx (heq ▸ hj)
          simp [M1, hi, hj, hx, hxi, hxj]
      simp_rw [hsum]
      simpa [O55Form] using hij
    · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
      have h0 : ∀ x : Fin 10, M1 x i * M1 x j = 0 := by
        intro x
        by_cases hx : x ∈ S
        · have hxj : x ≠ j := fun heq => hj (heq ▸ hx)
          simp [M1, hi, hj, hx, hxj]
        · have hxi : x ≠ i := fun heq => hx (heq ▸ hi)
          simp [M1, hi, hj, hx, hxi]
      simp [h0, O55Form, Matrix.diagonal_apply, hne]
    · have hne : i ≠ j := fun heq => hi (heq ▸ hj)
      have h0 : ∀ x : Fin 10, M1 x i * M1 x j = 0 := by
        intro x
        by_cases hx : x ∈ S
        · have hxi : x ≠ i := fun heq => hi (heq ▸ hx)
          simp [M1, hi, hj, hx, hxi]
        · have hxj : x ≠ j := fun heq => hx (heq ▸ hj)
          simp [M1, hi, hj, hx, hxj]
      simp [h0, O55Form, Matrix.diagonal_apply, hne]
    · have h0 : ∀ x : Fin 10,
          (if x.val < 5 then (1 : ℝ) else -1) * M1 x i * M1 x j =
            if x = i ∧ x = j then (if x.val < 5 then (1 : ℝ) else -1) else 0 := by
        intro x
        by_cases hxi : x = i <;> by_cases hxj : x = j <;>
          simp [M1, hi, hj, hxi, hxj]
      simp_rw [h0]
      by_cases h : i = j
      · subst h
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
        simp [O55Form]
      · have h0' : ∀ x : Fin 10,
            (if x = i ∧ x = j then (if x.val < 5 then (1 : ℝ) else -1) else 0) = 0 := by
          intro x
          by_cases hx : x = i ∧ x = j
          · exact False.elim (h (hx.1.symm.trans hx.2))
          · simp [hx]
        simp [h0', O55Form, Matrix.diagonal_apply, h]
  have hM2_orth : M2ᵀ * O55Form (𝕜 := ℝ) * M2 = O55Form (𝕜 := ℝ) := by
    have hg_orth : ((g : GL10) : O55Matrix)ᵀ * O55Form (𝕜 := ℝ) * ((g : GL10) : O55Matrix) =
        O55Form (𝕜 := ℝ) := g.2
    ext i j
    have hij := congrFun (congrFun hg_orth i) j
    rw [O55Form_conj_apply] at hij ⊢
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have h0 : ∀ x : Fin 10,
          (if x.val < 5 then (1 : ℝ) else -1) * M2 x i * M2 x j =
            if x = i ∧ x = j then (if x.val < 5 then (1 : ℝ) else -1) else 0 := by
        intro x
        by_cases hxi : x = i <;> by_cases hxj : x = j <;>
          simp [M2, hi, hj, hxi, hxj]
      simp_rw [h0]
      by_cases h : i = j
      · subst h
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
        simp [O55Form]
      · have h0' : ∀ x : Fin 10,
            (if x = i ∧ x = j then (if x.val < 5 then (1 : ℝ) else -1) else 0) = 0 := by
          intro x
          by_cases hx : x = i ∧ x = j
          · exact False.elim (h (hx.1.symm.trans hx.2))
          · simp [hx]
        simp [h0', O55Form, Matrix.diagonal_apply, h]
    · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
      have h0 : ∀ x : Fin 10, M2 x i * M2 x j = 0 := by
        intro x
        by_cases hx : x ∈ S
        · have hxj : x ≠ j := fun heq => hj (heq ▸ hx)
          simp [M2, hi, hj, hx, hxj]
        · have hxi : x ≠ i := fun heq => hx (heq ▸ hi)
          simp [M2, hi, hj, hx, hxi]
      simp [h0, O55Form, Matrix.diagonal_apply, hne]
    · have hne : i ≠ j := fun heq => hi (heq ▸ hj)
      have h0 : ∀ x : Fin 10, M2 x i * M2 x j = 0 := by
        intro x
        by_cases hx : x ∈ S
        · have hxi : x ≠ i := fun heq => hi (heq ▸ hx)
          simp [M2, hi, hj, hx, hxi]
        · have hxj : x ≠ j := fun heq => hx (heq ▸ hj)
          simp [M2, hi, hj, hx, hxj]
      simp [h0, O55Form, Matrix.diagonal_apply, hne]
    · have hsum : ∀ x : Fin 10,
          (if x.val < 5 then (1 : ℝ) else -1) * M2 x i * M2 x j =
          (if x.val < 5 then (1 : ℝ) else -1) *
            ((g : GL10) : O55Matrix) x i * ((g : GL10) : O55Matrix) x j := by
        intro x
        by_cases hx : x ∈ S
        · rw [hg x i (Or.inl ⟨hx, hi⟩), hg x j (Or.inl ⟨hx, hj⟩)]
          have hxi : x ≠ i := fun heq => hi (heq ▸ hx)
          have hxj : x ≠ j := fun heq => hj (heq ▸ hx)
          simp [M2, hi, hj, hx, hxi, hxj]
        · simp [M2, hi, hj, hx]
      simp_rw [hsum]
      simpa [O55Form] using hij
  let g1 : OrthogonalGroup55 := ⟨⟨M1, M1i, hM1_mul, hM1i_mul⟩, hM1_orth⟩
  let g2 : OrthogonalGroup55 := ⟨⟨M2, M2i, hM2_mul, hM2i_mul⟩, hM2_orth⟩
  have hg1 : g1 ∈ blockOrthogonalFactor S := fun i j hij => by
    have hnot : ¬ (i ∈ S ∧ j ∈ S) := by
      rcases hij with h | h <;> tauto
    change M1 i j = if i = j then 1 else 0
    simp [M1, hnot]
  have hg2 : g2 ∈ blockOrthogonalFactor Sᶜ := fun i j hij => by
    have hnot : ¬ (i ∉ S ∧ j ∉ S) := by
      rcases hij with h | h
      · exact fun h' => h'.1 (Finset.notMem_compl.mp h)
      · exact fun h' => h'.2 (Finset.notMem_compl.mp h)
    change M2 i j = if i = j then 1 else 0
    simp [M2, hnot]
  refine ⟨⟨g1, hg1⟩, ⟨g2, hg2⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  ext i j
  change (M1 * M2) i j = ((g : GL10) : O55Matrix) i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · have hsum : ∀ k : Fin 10, M1 i k * M2 k j =
        if k = j then ((g : GL10) : O55Matrix) i j else 0 := by
      intro k
      by_cases hk : k = j
      · subst hk; simp [M1, M2, hi, hj]
      · by_cases hkS : k ∈ S <;> simp [M2, hj, hk, hkS]
    simp_rw [hsum]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  · rw [hg i j (Or.inl ⟨hi, hj⟩)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ S
    · have hne : k ≠ j := fun heq => hj (heq ▸ hk)
      simp [M2, hk, hj, hne]
    · have hne : i ≠ k := fun heq => hk (heq ▸ hi)
      simp [M1, hi, hk, hne]
  · rw [hg i j (Or.inr ⟨hi, hj⟩)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ S
    · have hne : i ≠ k := fun heq => hi (heq ▸ hk)
      simp [M1, hi, hk, hne]
    · have hne : k ≠ j := fun heq => hk (heq ▸ hj)
      simp [M2, hk, hj, hne]
  · have hsum : ∀ k : Fin 10, M1 i k * M2 k j =
        if i = k then ((g : GL10) : O55Matrix) i j else 0 := by
      intro k
      by_cases hk : i = k
      · subst hk; simp [M1, M2, hi, hj]
      · by_cases hkS : k ∈ S <;> simp [M1, hi, hk, hkS]
    simp_rw [hsum]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp

/-- Product isomorphism
`blockOrthogonalFactor S × blockOrthogonalFactor Sᶜ ≃* blockOrthogonalProductSubgroup S`. -/
def blockOrthogonalProductSubgroup_mulEquiv (S : Finset (Fin 10)) :
    (blockOrthogonalFactor S × blockOrthogonalFactor Sᶜ) ≃*
      blockOrthogonalProductSubgroup S :=
  let φ : (blockOrthogonalFactor S × blockOrthogonalFactor Sᶜ) →*
      blockOrthogonalProductSubgroup S :=
    { toFun := fun p => ⟨p.1.1 * p.2.1,
        (blockOrthogonalProductSubgroup S).mul_mem
          (blockOrthogonalFactor_le_product S p.1.2)
          (by
            have hle : blockOrthogonalFactor Sᶜ ≤ blockOrthogonalProductSubgroup Sᶜ :=
              blockOrthogonalFactor_le_product Sᶜ
            intro i j hij
            have hij' : (i ∈ Sᶜ ∧ j ∉ Sᶜ) ∨ (i ∉ Sᶜ ∧ j ∈ Sᶜ) := by
              rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨Finset.notMem_compl.mpr h1, Finset.mem_compl.mpr h2⟩
              · exact Or.inl ⟨Finset.mem_compl.mpr h1, Finset.notMem_compl.mpr h2⟩
            exact hle p.2.2 i j hij')⟩
      map_one' := Subtype.ext (one_mul 1)
      map_mul' := fun p q => by
        apply Subtype.ext
        change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
        have hcomm := blockOrthogonalFactor_comm S q.1.2 p.2.2
        calc
          (p.1.1 * q.1.1) * (p.2.1 * q.2.1)
              = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
          _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [hcomm]
          _ = (p.1.1 * p.2.1) * (q.1.1 * q.2.1) := by group }
  have hinj : Function.Injective φ := by
    intro p q hpq
    have hmul : p.1.1 * p.2.1 = q.1.1 * q.2.1 := congrArg Subtype.val hpq
    have hleft : q.1.1⁻¹ * p.1.1 = q.2.1 * p.2.1⁻¹ := by
      calc
        q.1.1⁻¹ * p.1.1 = q.1.1⁻¹ * (p.1.1 * p.2.1) * p.2.1⁻¹ := by group
        _ = q.1.1⁻¹ * (q.1.1 * q.2.1) * p.2.1⁻¹ := by rw [hmul]
        _ = q.2.1 * p.2.1⁻¹ := by group
    have hmem1 : q.1.1⁻¹ * p.1.1 ∈ blockOrthogonalFactor S :=
      (blockOrthogonalFactor S).mul_mem ((blockOrthogonalFactor S).inv_mem q.1.2) p.1.2
    have hmem2 : q.1.1⁻¹ * p.1.1 ∈ blockOrthogonalFactor Sᶜ := by
      rw [hleft]
      exact (blockOrthogonalFactor Sᶜ).mul_mem q.2.2 ((blockOrthogonalFactor Sᶜ).inv_mem p.2.2)
    have hbot : q.1.1⁻¹ * p.1.1 = 1 :=
      Subgroup.mem_bot.mp ((disjoint_iff.mp (blockOrthogonalFactor_disjoint S)) ▸
        ⟨hmem1, hmem2⟩)
    have h1 : p.1 = q.1 := by
      apply Subtype.ext
      exact (inv_mul_eq_one.mp hbot).symm
    have h2 : p.2 = q.2 := by
      apply Subtype.ext
      have hbot2 : q.2.1 * p.2.1⁻¹ = 1 := hleft ▸ hbot
      exact (mul_inv_eq_one.mp hbot2).symm
    exact Prod.ext h1 h2
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    obtain ⟨g1, g2, h12⟩ := blockOrthogonalFactor_mem_O55Form_restrict S hg
    exact ⟨(g1, g2), Subtype.ext h12⟩
  MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Standard indefinite signature `(p, q)` diagonal metric `diag(+1^p, -1^q)`. -/
def pqForm (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.diagonal (fun i : Fin (p + q) => if i.val < p then 1 else -1)

theorem pqForm_sq (p q : ℕ) : pqForm p q * pqForm p q = 1 := by
  ext i j
  simp only [pqForm, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> norm_num

/-- Indefinite orthogonal group `O(p, q)` preserving `pqForm p q`. -/
def indefiniteOrthogonalGroup (p q : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (p + q)) ℝ) where
  carrier := { A |
    (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * pqForm p q *
      (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) = pqForm p q }
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB
    change ((A * B : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ) :
        Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * pqForm p q *
      ((A * B : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ) :
        Matrix (Fin (p + q)) (Fin (p + q)) ℝ) = pqForm p q
    rw [Units.val_mul, Matrix.transpose_mul]
    calc
      ((B : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ *
          (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * pqForm p q) *
          ((A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *
            (B : Matrix (Fin (p + q)) (Fin (p + q)) ℝ))
          = (B : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ *
              ((A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * pqForm p q *
                (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) *
              (B : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) := by noncomm_ring
      _ = (B : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * pqForm p q *
            (B : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) := by rw [hA]
      _ = pqForm p q := hB
  inv_mem' := by
    intro A hA
    change ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ) :
        Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * pqForm p q *
      ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ) :
        Matrix (Fin (p + q)) (Fin (p + q)) ℝ) = pqForm p q
    let Ai : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
      (A⁻¹ : Matrix.GeneralLinearGroup (Fin (p + q)) ℝ)
    have hmul : (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) * Ai = 1 := by
      dsimp [Ai]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      Aiᵀ * pqForm p q * Ai
          = Aiᵀ * ((A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * pqForm p q *
              (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) * Ai := by rw [hA]
      _ = ((A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) * Ai)ᵀ * pqForm p q *
            ((A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) * Ai) := by
          rw [Matrix.transpose_mul]
          noncomm_ring
      _ = pqForm p q := by rw [hmul]; simp

/-- Canonical coordinate subset in `Fin 10` for the `(p, q)` sector inside `(5, 5)`. -/
def canonPQFinset (p q : ℕ) : Finset (Fin 10) :=
  Finset.univ.filter fun i : Fin 10 => i.val < p ∨ (5 ≤ i.val ∧ i.val < 5 + q)

/-- Canonical index equivalence `Fin (p + q) ⊕ Fin ((5 - p) + (5 - q)) ≃ Fin 10`. -/
def canonPQEquiv (p q : ℕ) (hp : p ≤ 5) (hq : q ≤ 5) :
    Fin (p + q) ⊕ Fin ((5 - p) + (5 - q)) ≃ Fin 10 where
  toFun s := match s with
    | .inl k => have hk := k.isLt
        if hkp : k.val < p then ⟨k.val, by omega⟩ else ⟨5 + (k.val - p), by omega⟩
    | .inr k => have hk := k.isLt
        if hkp : k.val < 5 - p then ⟨p + k.val, by omega⟩
        else ⟨5 + q + (k.val - (5 - p)), by omega⟩
  invFun i :=
    have hi := i.isLt
    if h1 : i.val < p then .inl ⟨i.val, by omega⟩
    else if h2 : i.val < 5 then .inr ⟨i.val - p, by omega⟩
    else if h3 : i.val < 5 + q then .inl ⟨p + (i.val - 5), by omega⟩
    else .inr ⟨(5 - p) + (i.val - (5 + q)), by omega⟩
  left_inv s := by
    rcases s with ⟨k, hk⟩ | ⟨k, hk⟩
    · dsimp
      by_cases hkp : k < p
      · simp only [dif_pos hkp, dif_pos (by omega : k < p)]
      · have h5p : ¬ (5 + (k - p) < p) := by omega
        have h55 : ¬ (5 + (k - p) < 5) := by omega
        have h5q : 5 + (k - p) < 5 + q := by omega
        simp only [dif_neg hkp, dif_neg h5p, dif_neg h55, dif_pos h5q]
        congr 1; apply Fin.ext; dsimp; omega
    · dsimp
      by_cases hkp : k < 5 - p
      · have h5p : ¬ (p + k < p) := by omega
        have h55 : p + k < 5 := by omega
        simp only [dif_pos hkp, dif_neg h5p, dif_pos h55]
        congr 1; apply Fin.ext; dsimp; omega
      · have h5p : ¬ (5 + q + (k - (5 - p)) < p) := by omega
        have h55 : ¬ (5 + q + (k - (5 - p)) < 5) := by omega
        have h5q : ¬ (5 + q + (k - (5 - p)) < 5 + q) := by omega
        simp only [dif_neg hkp, dif_neg h5p, dif_neg h55, dif_neg h5q]
        congr 1; apply Fin.ext; dsimp; omega
  right_inv i := by
    rcases i with ⟨i, hi⟩
    dsimp
    by_cases h1 : i < p
    · have hkp : i < p := h1
      simp only [dif_pos h1, dif_pos hkp]
    · by_cases h2 : i < 5
      · have hkp : i - p < 5 - p := by omega
        simp only [dif_neg h1, dif_pos h2, dif_pos hkp]
        apply Fin.ext; dsimp; omega
      · by_cases h3 : i < 5 + q
        · have hkp : ¬ (p + (i - 5) < p) := by omega
          simp only [dif_neg h1, dif_neg h2, dif_pos h3, dif_neg hkp]
          apply Fin.ext; dsimp; omega
        · have hkp : ¬ ((5 - p) + (i - (5 + q)) < 5 - p) := by omega
          simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg hkp]
          apply Fin.ext; dsimp; omega

theorem canonPQEquiv_mem_finset (p q : ℕ) (hp : p ≤ 5) (hq : q ≤ 5)
    (s : Fin (p + q) ⊕ Fin ((5 - p) + (5 - q))) :
    canonPQEquiv p q hp hq s ∈ canonPQFinset p q ↔ s.isLeft := by
  rcases s with ⟨k, hk⟩ | ⟨k, hk⟩
  · dsimp [canonPQFinset, canonPQEquiv]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hkp : k < p
    · rw [dif_pos hkp]; left; exact hkp
    · rw [dif_neg hkp]; right; dsimp; omega
  · dsimp [canonPQFinset, canonPQEquiv]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hmem
      exfalso
      by_cases hkp : k < 5 - p
      · rw [dif_pos hkp] at hmem
        rcases hmem with h1 | ⟨h2, _⟩
        · dsimp at h1; omega
        · dsimp at h2; omega
      · rw [dif_neg hkp] at hmem
        rcases hmem with h1 | ⟨_, h2⟩
        · dsimp at h1; omega
        · dsimp at h2; omega
    · intro h; simp at h

theorem canonPQEquiv_reindex_form (p q : ℕ) (hp : p ≤ 5) (hq : q ≤ 5) :
    Matrix.reindex (canonPQEquiv p q hp hq) (canonPQEquiv p q hp hq)
        (Matrix.fromBlocks (pqForm p q) 0 0 (pqForm (5 - p) (5 - q))) =
      O55Form := by
  ext i j
  obtain ⟨s, rfl⟩ := (canonPQEquiv p q hp hq).surjective i
  obtain ⟨t, rfl⟩ := (canonPQEquiv p q hp hq).surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, (canonPQEquiv p q hp hq).symm_apply_apply,
    (canonPQEquiv p q hp hq).symm_apply_apply]
  rcases s with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases t with ⟨b, hb⟩ | ⟨b, hb⟩
  · simp only [Matrix.fromBlocks_apply₁₁, pqForm, Matrix.diagonal_apply, O55Form]
    have hinj : canonPQEquiv p q hp hq (.inl ⟨a, ha⟩) =
        canonPQEquiv p q hp hq (.inl ⟨b, hb⟩) ↔ (⟨a, ha⟩ : Fin (p + q)) = ⟨b, hb⟩ :=
      (Equiv.apply_eq_iff_eq _).trans (by simp)
    by_cases hab : (⟨a, ha⟩ : Fin (p + q)) = ⟨b, hb⟩
    · have hab' : a = b := Fin.mk.inj hab
      subst hab'
      rw [if_pos rfl, if_pos rfl]
      dsimp [canonPQEquiv]
      split_ifs <;> simp_all <;> omega
    · have hne : canonPQEquiv p q hp hq (.inl ⟨a, ha⟩) ≠
          canonPQEquiv p q hp hq (.inl ⟨b, hb⟩) := fun h => hab (hinj.mp h)
      simp [hab, hne]
  · have hne : canonPQEquiv p q hp hq (.inl ⟨a, ha⟩) ≠
        canonPQEquiv p q hp hq (.inr ⟨b, hb⟩) := by
      intro h
      exact absurd (congrArg (canonPQEquiv p q hp hq).symm h) (by simp)
    simp [Matrix.fromBlocks_apply₁₂, O55Form, hne]
  · have hne : canonPQEquiv p q hp hq (.inr ⟨a, ha⟩) ≠
        canonPQEquiv p q hp hq (.inl ⟨b, hb⟩) := by
      intro h
      exact absurd (congrArg (canonPQEquiv p q hp hq).symm h) (by simp)
    simp [Matrix.fromBlocks_apply₂₁, O55Form, hne]
  · simp only [Matrix.fromBlocks_apply₂₂, pqForm, Matrix.diagonal_apply, O55Form]
    have hinj : canonPQEquiv p q hp hq (.inr ⟨a, ha⟩) =
        canonPQEquiv p q hp hq (.inr ⟨b, hb⟩) ↔
        (⟨a, ha⟩ : Fin ((5 - p) + (5 - q))) = ⟨b, hb⟩ :=
      (Equiv.apply_eq_iff_eq _).trans (by simp)
    by_cases hab : (⟨a, ha⟩ : Fin ((5 - p) + (5 - q))) = ⟨b, hb⟩
    · have hab' : a = b := Fin.mk.inj hab
      subst hab'
      rw [if_pos rfl, if_pos rfl]
      dsimp [canonPQEquiv]
      split_ifs <;> simp_all <;> omega
    · have hne : canonPQEquiv p q hp hq (.inr ⟨a, ha⟩) ≠
          canonPQEquiv p q hp hq (.inr ⟨b, hb⟩) := fun h => hab (hinj.mp h)
      simp [hab, hne]

/-- Canonical block-orthogonal embedding `O(p, q) × O(5 - p, 5 - q) →* O(5, 5)`. -/
def embedOpqO5p5q (p q : ℕ) (hp : p ≤ 5) (hq : q ≤ 5) :
    indefiniteOrthogonalGroup p q × indefiniteOrthogonalGroup (5 - p) (5 - q) →*
      OrthogonalGroup55 where
  toFun pair :=
    let e := canonPQEquiv p q hp hq
    let re := Matrix.reindexAlgEquiv ℝ ℝ e
    let M : O55Matrix := re (Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1)
    let Minv : O55Matrix := re (Matrix.fromBlocks (pair.1.1⁻¹ : _) 0 0 (pair.2.1⁻¹ : _))
    have hMul : M * Minv = 1 := by
      rw [← map_mul, Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    have hInvMul : Minv * M = 1 := by
      rw [← map_mul, Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    let g : GL10 := ⟨M, Minv, hMul, hInvMul⟩
    ⟨g, (by
      change Mᵀ * O55Form * M = O55Form
      rw [← canonPQEquiv_reindex_form p q hp hq]
      change (re (Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1))ᵀ *
          re (Matrix.fromBlocks (pqForm p q) 0 0 (pqForm (5 - p) (5 - q))) *
          re (Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1) =
        re (Matrix.fromBlocks (pqForm p q) 0 0 (pqForm (5 - p) (5 - q)))
      have hT : (re (Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1))ᵀ =
          re ((Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1)ᵀ) := by
        ext i j; simp [re, Matrix.reindex_apply]
      rw [hT, ← map_mul, ← map_mul]
      congr 1
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      have h1 : pair.1.1.1ᵀ * pqForm p q * pair.1.1.1 = pqForm p q := pair.1.2
      have h2 : pair.2.1.1ᵀ * pqForm (5 - p) (5 - q) * pair.2.1.1 = pqForm (5 - p) (5 - q) :=
        pair.2.2
      rw [h1, h2])⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.reindexAlgEquiv ℝ ℝ (canonPQEquiv p q hp hq)
      (Matrix.fromBlocks (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]
  map_mul' a b := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.reindexAlgEquiv ℝ ℝ (canonPQEquiv p q hp hq)
        (Matrix.fromBlocks (a.1.1.1 * b.1.1.1) 0 0 (a.2.1.1 * b.2.1.1)) =
      Matrix.reindexAlgEquiv ℝ ℝ (canonPQEquiv p q hp hq)
          (Matrix.fromBlocks a.1.1.1 0 0 a.2.1.1) *
        Matrix.reindexAlgEquiv ℝ ℝ (canonPQEquiv p q hp hq)
          (Matrix.fromBlocks b.1.1.1 0 0 b.2.1.1)
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp

theorem embedOpqO5p5q_injective (p q : ℕ) (hp : p ≤ 5) (hq : q ≤ 5) :
    Function.Injective (embedOpqO5p5q p q hp hq) := by
  intro a b hab
  have hM := congrArg (fun x : OrthogonalGroup55 =>
    (Matrix.reindexAlgEquiv ℝ ℝ (canonPQEquiv p q hp hq)).symm ((x : GL10) : O55Matrix)) hab
  simp only [embedOpqO5p5q, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.symm_apply_apply] at hM
  have h1 : a.1.1.1 = b.1.1.1 := congrArg Matrix.toBlocks₁₁ hM
  have h2 : a.2.1.1 = b.2.1.1 := congrArg Matrix.toBlocks₂₂ hM
  exact Prod.ext (Subtype.ext (Units.ext h1)) (Subtype.ext (Units.ext h2))

theorem embedOpqO5p5q_range (p q : ℕ) (hp : p ≤ 5) (hq : q ≤ 5) :
    (embedOpqO5p5q p q hp hq).range = blockOrthogonalProductSubgroup (canonPQFinset p q) := by
  let e := canonPQEquiv p q hp hq
  ext g
  constructor
  · rintro ⟨pair, rfl⟩ i j hij
    obtain ⟨s, rfl⟩ := e.surjective i
    obtain ⟨t, rfl⟩ := e.surjective j
    have hs := canonPQEquiv_mem_finset p q hp hq s
    have ht := canonPQEquiv_mem_finset p q hp hq t
    change (Matrix.reindex e e (Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1)) (e s) (e t) = 0
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    rcases s with a | a <;> rcases t with b | b
    · exfalso; rcases hij with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 (ht.mpr rfl)
      · exact h1 (hs.mpr rfl)
    · rfl
    · rfl
    · exfalso; rcases hij with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (hs.mp h1) (by simp)
      · exact absurd (ht.mp h2) (by simp)
  · intro hg
    let M : Matrix (Fin (p + q) ⊕ Fin ((5 - p) + (5 - q)))
        (Fin (p + q) ⊕ Fin ((5 - p) + (5 - q))) ℝ :=
      Matrix.reindex e.symm e.symm ((g : GL10) : O55Matrix)
    let Mi : Matrix (Fin (p + q) ⊕ Fin ((5 - p) + (5 - q)))
        (Fin (p + q) ⊕ Fin ((5 - p) + (5 - q))) ℝ :=
      Matrix.reindex e.symm e.symm (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix)
    have hgi : g⁻¹ ∈ blockOrthogonalProductSubgroup (canonPQFinset p q) :=
      (blockOrthogonalProductSubgroup (canonPQFinset p q)).inv_mem hg
    have hM12 : M.toBlocks₁₂ = 0 := by
      ext a b
      exact hg (e (.inl a)) (e (.inr b))
        (Or.inl ⟨(canonPQEquiv_mem_finset p q hp hq (.inl a)).mpr rfl,
          fun h => absurd ((canonPQEquiv_mem_finset p q hp hq (.inr b)).mp h) (by simp)⟩)
    have hM21 : M.toBlocks₂₁ = 0 := by
      ext a b
      exact hg (e (.inr a)) (e (.inl b))
        (Or.inr ⟨fun h => absurd ((canonPQEquiv_mem_finset p q hp hq (.inr a)).mp h) (by simp),
          (canonPQEquiv_mem_finset p q hp hq (.inl b)).mpr rfl⟩)
    have hMi12 : Mi.toBlocks₁₂ = 0 := by
      ext a b
      exact hgi (e (.inl a)) (e (.inr b))
        (Or.inl ⟨(canonPQEquiv_mem_finset p q hp hq (.inl a)).mpr rfl,
          fun h => absurd ((canonPQEquiv_mem_finset p q hp hq (.inr b)).mp h) (by simp)⟩)
    have hMi21 : Mi.toBlocks₂₁ = 0 := by
      ext a b
      exact hgi (e (.inr a)) (e (.inl b))
        (Or.inr ⟨fun h => absurd ((canonPQEquiv_mem_finset p q hp hq (.inr a)).mp h) (by simp),
          (canonPQEquiv_mem_finset p q hp hq (.inl b)).mpr rfl⟩)
    have hMMi : M * Mi = 1 := by
      rw [show M = (Matrix.reindexAlgEquiv ℝ ℝ e).symm ((g : GL10) : O55Matrix) from rfl,
        show Mi = (Matrix.reindexAlgEquiv ℝ ℝ e).symm (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix)
          from rfl, ← map_mul]
      have hmul : ((g : GL10) : O55Matrix) * (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) = 1 := by
        change ((g : GL10) : O55Matrix) * (((g : GL10)⁻¹ : GL10) : O55Matrix) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hmul, map_one]
    have hMiM : Mi * M = 1 := by
      rw [show M = (Matrix.reindexAlgEquiv ℝ ℝ e).symm ((g : GL10) : O55Matrix) from rfl,
        show Mi = (Matrix.reindexAlgEquiv ℝ ℝ e).symm (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix)
          from rfl, ← map_mul]
      have hmul : (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) * ((g : GL10) : O55Matrix) = 1 := by
        change (((g : GL10)⁻¹ : GL10) : O55Matrix) * ((g : GL10) : O55Matrix) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hmul, map_one]
    rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks Mi,
      hM12, hM21, hMi12, hMi21, Matrix.fromBlocks_multiply] at hMMi hMiM
    have hA_mul : M.toBlocks₁₁ * Mi.toBlocks₁₁ = 1 := by
      ext a b
      have h := congrFun (congrFun (congrArg Matrix.toBlocks₁₁ hMMi) a) b
      simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using h
    have hA_inv : Mi.toBlocks₁₁ * M.toBlocks₁₁ = 1 := by
      ext a b
      have h := congrFun (congrFun (congrArg Matrix.toBlocks₁₁ hMiM) a) b
      simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using h
    have hB_mul : M.toBlocks₂₂ * Mi.toBlocks₂₂ = 1 := by
      ext a b
      have h := congrFun (congrFun (congrArg Matrix.toBlocks₂₂ hMMi) a) b
      simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using h
    have hB_inv : Mi.toBlocks₂₂ * M.toBlocks₂₂ = 1 := by
      ext a b
      have h := congrFun (congrFun (congrArg Matrix.toBlocks₂₂ hMiM) a) b
      simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using h
    have hMorth : Mᵀ * Matrix.fromBlocks (pqForm p q) 0 0 (pqForm (5 - p) (5 - q)) * M =
        Matrix.fromBlocks (pqForm p q) 0 0 (pqForm (5 - p) (5 - q)) := by
      have hg_orth : ((g : GL10) : O55Matrix)ᵀ * O55Form * ((g : GL10) : O55Matrix) = O55Form := g.2
      have hre := congrArg (Matrix.reindexAlgEquiv ℝ ℝ e).symm hg_orth
      rw [map_mul, map_mul] at hre
      have hT : (Matrix.reindexAlgEquiv ℝ ℝ e).symm ((g : GL10) : O55Matrix)ᵀ = Mᵀ := by
        ext s t; rfl
      have hF : (Matrix.reindexAlgEquiv ℝ ℝ e).symm O55Form =
          Matrix.fromBlocks (pqForm p q) 0 0 (pqForm (5 - p) (5 - q)) := by
        rw [← canonPQEquiv_reindex_form p q hp hq]
        exact (Matrix.reindexAlgEquiv ℝ ℝ e).symm_apply_apply _
      rw [hT, hF] at hre
      exact hre
    rw [← Matrix.fromBlocks_toBlocks M, hM12, hM21, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hMorth
    have hA_orth : M.toBlocks₁₁ᵀ * pqForm p q * M.toBlocks₁₁ = pqForm p q := by
      simpa using congrArg Matrix.toBlocks₁₁ hMorth
    have hB_orth : M.toBlocks₂₂ᵀ * pqForm (5 - p) (5 - q) * M.toBlocks₂₂ = pqForm (5 - p) (5 - q) := by
      simpa using congrArg Matrix.toBlocks₂₂ hMorth
    let A : indefiniteOrthogonalGroup p q := ⟨⟨M.toBlocks₁₁, Mi.toBlocks₁₁, hA_mul, hA_inv⟩, hA_orth⟩
    let B : indefiniteOrthogonalGroup (5 - p) (5 - q) :=
      ⟨⟨M.toBlocks₂₂, Mi.toBlocks₂₂, hB_mul, hB_inv⟩, hB_orth⟩
    refine ⟨(A, B), ?_⟩
    apply Subtype.ext
    apply Units.ext
    change Matrix.reindexAlgEquiv ℝ ℝ e (Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂) =
      ((g : GL10) : O55Matrix)
    have hMeq : Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ = M := by
      rw [← hM12, ← hM21]
      exact Matrix.fromBlocks_toBlocks M
    rw [hMeq]
    exact (Matrix.reindexAlgEquiv ℝ ℝ e).apply_symm_apply ((g : GL10) : O55Matrix)

theorem blockOrthogonalProduct_canonPQ_5_0_eq_K_O5xO5 :
    blockOrthogonalProductSubgroup (canonPQFinset 5 0) = K_O5xO5 := by
  ext g
  have hS : canonPQFinset 5 0 = Finset.univ.filter (fun i : Fin 10 => i.val < 5) := by
    ext i; simp [canonPQFinset]
  rw [hS, mem_K_O5xO5_iff]
  change (∀ i j : Fin 10, _ → ((g : GL10) : O55Matrix) i j = 0) ↔ _
  have hvalL (x : Fin 5) : (@finSumFinEquiv 5 5 (.inl x) : Fin 10).val = x.val := rfl
  have hvalR (x : Fin 5) : (@finSumFinEquiv 5 5 (.inr x) : Fin 10).val = 5 + x.val := by
    simp [finSumFinEquiv]; omega
  constructor
  · intro hg
    constructor
    · ext a b
      have ha := a.isLt
      have hb := b.isLt
      have hij : (@finSumFinEquiv 5 5 (.inl a) ∈ Finset.univ.filter (fun i : Fin 10 => i.val < 5) ∧
          @finSumFinEquiv 5 5 (.inr b) ∉ Finset.univ.filter (fun i : Fin 10 => i.val < 5)) ∨
          (@finSumFinEquiv 5 5 (.inl a) ∉ Finset.univ.filter (fun i : Fin 10 => i.val < 5) ∧
          @finSumFinEquiv 5 5 (.inr b) ∈ Finset.univ.filter (fun i : Fin 10 => i.val < 5)) := by
        left; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvalL, hvalR]; omega
      have h0 := hg (@finSumFinEquiv 5 5 (.inl a)) (@finSumFinEquiv 5 5 (.inr b)) hij
      change (gl10ToSplitMat g.1).toBlocks₁₂ a b = 0
      dsimp [gl10ToSplitMat, mat55EquivO55Matrix, finSumFinEquiv]
      exact h0
    · ext a b
      have ha := a.isLt
      have hb := b.isLt
      have hij : (@finSumFinEquiv 5 5 (.inr a) ∈ Finset.univ.filter (fun i : Fin 10 => i.val < 5) ∧
          @finSumFinEquiv 5 5 (.inl b) ∉ Finset.univ.filter (fun i : Fin 10 => i.val < 5)) ∨
          (@finSumFinEquiv 5 5 (.inr a) ∉ Finset.univ.filter (fun i : Fin 10 => i.val < 5) ∧
          @finSumFinEquiv 5 5 (.inl b) ∈ Finset.univ.filter (fun i : Fin 10 => i.val < 5)) := by
        right; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvalL, hvalR]; omega
      have h0 := hg (@finSumFinEquiv 5 5 (.inr a)) (@finSumFinEquiv 5 5 (.inl b)) hij
      change (gl10ToSplitMat g.1).toBlocks₂₁ a b = 0
      dsimp [gl10ToSplitMat, mat55EquivO55Matrix, finSumFinEquiv]
      exact h0
  · rintro ⟨h12, h21⟩ i j hij
    obtain ⟨s, rfl⟩ := (@finSumFinEquiv 5 5).surjective i
    obtain ⟨t, rfl⟩ := (@finSumFinEquiv 5 5).surjective j
    have hsub : ((g : GL10) : O55Matrix) (finSumFinEquiv s) (finSumFinEquiv t) =
        gl10ToSplitMat g.1 s t := by
      simp [gl10ToSplitMat, mat55EquivO55Matrix]
    rw [hsub]
    rcases s with a | a <;> rcases t with b | b
    · exfalso
      have ha := a.isLt
      have hb := b.isLt
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvalL] at h1 h2 <;> omega
    · exact congrFun (congrFun h12 a) b
    · exact congrFun (congrFun h21 a) b
    · exfalso
      have ha := a.isLt
      have hb := b.isLt
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvalR] at h1 h2 <;> omega

private def finAddFlip (p q : ℕ) : Fin (p + q) ≃ Fin (q + p) where
  toFun k := have hk := k.isLt; if h : k.val < p then ⟨q + k.val, by omega⟩ else ⟨k.val - p, by omega⟩
  invFun k := have hk := k.isLt; if h : k.val < q then ⟨p + k.val, by omega⟩ else ⟨k.val - q, by omega⟩
  left_inv k := by
    rcases k with ⟨k, hk⟩
    dsimp
    by_cases hkp : k < p
    · have hqk : ¬ (q + k < q) := by omega
      simp only [dif_pos hkp, dif_neg hqk]
      apply Fin.ext; dsimp; omega
    · have hqk : k - p < q := by omega
      simp only [dif_neg hkp, dif_pos hqk]
      apply Fin.ext; dsimp; omega
  right_inv k := by
    rcases k with ⟨k, hk⟩
    dsimp
    by_cases hkq : k < q
    · have hpk : ¬ (p + k < p) := by omega
      simp only [dif_pos hkq, dif_neg hpk]
      apply Fin.ext; dsimp; omega
    · have hpk : k - q < p := by omega
      simp only [dif_neg hkq, dif_pos hpk]
      apply Fin.ext; dsimp; omega

private theorem finAddFlip_reindex_pqForm (p q : ℕ) :
    Matrix.reindex (finAddFlip p q) (finAddFlip p q) (pqForm p q) = -pqForm q p := by
  ext i j
  obtain ⟨a, rfl⟩ := (finAddFlip p q).surjective i
  obtain ⟨b, rfl⟩ := (finAddFlip p q).surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, (finAddFlip p q).symm_apply_apply,
    (finAddFlip p q).symm_apply_apply]
  by_cases hab : a = b
  · subst hab
    dsimp [pqForm, Matrix.diagonal_apply, finAddFlip]
    simp only [↓reduceIte]
    split_ifs <;> simp_all <;> omega
  · have hne : finAddFlip p q a ≠ finAddFlip p q b := fun h => hab ((finAddFlip p q).injective h)
    simp [pqForm, Matrix.diagonal_apply, hab, hne]

/-- Signature-flip isomorphism `O(p, q) ≃* O(q, p)`. -/
def indefiniteOrthogonalFlipEquiv (p q : ℕ) :
    indefiniteOrthogonalGroup p q ≃* indefiniteOrthogonalGroup q p :=
  let re := Matrix.reindexAlgEquiv ℝ ℝ (finAddFlip p q)
  let φ : indefiniteOrthogonalGroup p q →* indefiniteOrthogonalGroup q p :=
    { toFun := fun A =>
        let M : Matrix (Fin (q + p)) (Fin (q + p)) ℝ := re A.1.1
        let Mi : Matrix (Fin (q + p)) (Fin (q + p)) ℝ := re (A.1⁻¹ : _)
        have hM_mul : M * Mi = 1 := by rw [← map_mul]; simp
        have hMi_mul : Mi * M = 1 := by rw [← map_mul]; simp
        ⟨⟨M, Mi, hM_mul, hMi_mul⟩, by
          change Mᵀ * pqForm q p * M = pqForm q p
          have hneg : Mᵀ * (-pqForm q p) * M = -pqForm q p := by
            rw [← finAddFlip_reindex_pqForm p q]
            have hT : (re A.1.1)ᵀ = re (A.1.1ᵀ) := by ext i j; simp [re, Matrix.reindex_apply]
            change (re A.1.1)ᵀ * re (pqForm p q) * re A.1.1 = re (pqForm p q)
            rw [hT, ← map_mul, ← map_mul, A.2]
          have hneg' := congrArg Neg.neg hneg
          simpa [Matrix.mul_neg, Matrix.neg_mul, neg_neg] using hneg'⟩
      map_one' := Subtype.ext (Units.ext (by change re 1 = 1; exact map_one re))
      map_mul' := fun A B => Subtype.ext (Units.ext (by
        change re (A.1.1 * B.1.1) = re A.1.1 * re B.1.1
        exact map_mul re A.1.1 B.1.1)) }
  have hinj : Function.Injective φ := fun A B hAB => by
    have hM := congrArg (fun x : indefiniteOrthogonalGroup q p => re.symm x.1.1) hAB
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.symm_apply_apply] at hM
    exact Subtype.ext (Units.ext hM)
  have hsurj : Function.Surjective φ := fun B => by
    let M : Matrix (Fin (p + q)) (Fin (p + q)) ℝ := re.symm B.1.1
    let Mi : Matrix (Fin (p + q)) (Fin (p + q)) ℝ := re.symm (B.1⁻¹ : _)
    have hM_mul : M * Mi = 1 := by rw [← map_mul]; simp
    have hMi_mul : Mi * M = 1 := by rw [← map_mul]; simp
    refine ⟨⟨⟨M, Mi, hM_mul, hMi_mul⟩, ?_⟩, ?_⟩
    · change Mᵀ * pqForm p q * M = pqForm p q
      apply re.injective
      have hT : (re Mᵀ) = (re M)ᵀ := by ext i j; simp [re, Matrix.reindex_apply]
      rw [map_mul, map_mul, hT]
      change (re M)ᵀ * Matrix.reindex (finAddFlip p q) (finAddFlip p q) (pqForm p q) * re M =
        Matrix.reindex (finAddFlip p q) (finAddFlip p q) (pqForm p q)
      rw [finAddFlip_reindex_pqForm p q]
      simp only [M, AlgEquiv.apply_symm_apply, Matrix.mul_neg, Matrix.neg_mul]
      rw [B.2]
    · apply Subtype.ext
      apply Units.ext
      change re (re.symm B.1.1) = B.1.1
      exact re.apply_symm_apply B.1.1
  MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Canonical embedding `O(2, 4) × O(1, 3) →* O(5, 5)` via `canonPQEquiv 2 4` and signature flip. -/
def embedO24xO13 :
    indefiniteOrthogonalGroup 2 4 × indefiniteOrthogonalGroup 1 3 →* OrthogonalGroup55 :=
  (embedOpqO5p5q 2 4 (by omega) (by omega)).comp
    ((MulEquiv.refl (indefiniteOrthogonalGroup 2 4)).prodCongr
      (indefiniteOrthogonalFlipEquiv 1 3)).toMonoidHom

theorem embedO24xO13_injective : Function.Injective embedO24xO13 :=
  (embedOpqO5p5q_injective 2 4 (by omega) (by omega)).comp
    ((MulEquiv.refl (indefiniteOrthogonalGroup 2 4)).prodCongr
      (indefiniteOrthogonalFlipEquiv 1 3)).injective

theorem embedO24xO13_range :
    embedO24xO13.range = blockOrthogonalProductSubgroup (canonPQFinset 2 4) := by
  rw [← embedOpqO5p5q_range 2 4 (by omega) (by omega)]
  ext g
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := ((MulEquiv.refl (indefiniteOrthogonalGroup 2 4)).prodCongr
      (indefiniteOrthogonalFlipEquiv 1 3)).surjective q
    refine ⟨p, ?_⟩
    change embedOpqO5p5q 2 4 (by omega) (by omega)
      (((MulEquiv.refl (indefiniteOrthogonalGroup 2 4)).prodCongr
        (indefiniteOrthogonalFlipEquiv 1 3)) p) =
      embedOpqO5p5q 2 4 (by omega) (by omega) q
    rw [hp]

theorem embedO24xO13_det
    (pair : indefiniteOrthogonalGroup 2 4 × indefiniteOrthogonalGroup 1 3) :
    (((embedO24xO13 pair : OrthogonalGroup55) : GL10) : O55Matrix).det =
      pair.1.1.1.det * pair.2.1.1.det := by
  change (Matrix.reindex (canonPQEquiv 2 4 (by omega) (by omega))
    (canonPQEquiv 2 4 (by omega) (by omega))
    (Matrix.fromBlocks pair.1.1.1 0 0
      (Matrix.reindex (finAddFlip 1 3) (finAddFlip 1 3) pair.2.1.1))).det = _
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_reindex_self]

private def m4ToFin10 : Fin (2 + 4) ⊕ Fin (1 + 3) → Fin 10
  | .inl 0 => 0
  | .inl 1 => 1
  | .inl 2 => 5
  | .inl 3 => 7
  | .inl 4 => 8
  | .inl 5 => 9
  | .inr 0 => 6
  | .inr 1 => 2
  | .inr 2 => 3
  | .inr 3 => 4

private def fin10ToM4 : Fin 10 → Fin (2 + 4) ⊕ Fin (1 + 3)
  | 0 => .inl 0
  | 1 => .inl 1
  | 2 => .inr 1
  | 3 => .inr 2
  | 4 => .inr 3
  | 5 => .inl 2
  | 6 => .inr 0
  | 7 => .inl 3
  | 8 => .inl 4
  | 9 => .inl 5

/-- Equivalence aligning `(2, 4) ⊕ (1, 3)` with M4's `O55RelativisticSubalgebras.S24` and `S31`. -/
def m4EquivS24S31 : Fin (2 + 4) ⊕ Fin (1 + 3) ≃ Fin 10 where
  toFun := m4ToFin10
  invFun := fin10ToM4
  left_inv := by decide
  right_inv := by decide

theorem m4EquivS24S31_mem_S24 (s : Fin (2 + 4) ⊕ Fin (1 + 3)) :
    m4EquivS24S31 s ∈ O55RelativisticSubalgebras.S24 ↔ s.isLeft := by
  rcases s with a | a <;> fin_cases a <;> decide

theorem m4EquivS24S31_reindex_form :
    Matrix.reindex m4EquivS24S31 m4EquivS24S31
        (Matrix.fromBlocks (pqForm 2 4) 0 0 (-pqForm 1 3)) =
      O55Form := by
  ext i j
  obtain ⟨s, rfl⟩ := m4EquivS24S31.surjective i
  obtain ⟨t, rfl⟩ := m4EquivS24S31.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, m4EquivS24S31.symm_apply_apply,
    m4EquivS24S31.symm_apply_apply]
  rcases s with a | a <;> rcases t with b | b <;>
    fin_cases a <;> fin_cases b <;>
    norm_num [m4EquivS24S31, m4ToFin10, pqForm, O55Form, Matrix.diagonal_apply]

/-- M4-aligned embedding `O(2, 4) × O(1, 3) →* O(5, 5)` whose image equals
`blockOrthogonalProductSubgroup O55RelativisticSubalgebras.S24`. -/
def embedO24xO13_m4 :
    indefiniteOrthogonalGroup 2 4 × indefiniteOrthogonalGroup 1 3 →* OrthogonalGroup55 where
  toFun pair :=
    let re := Matrix.reindexAlgEquiv ℝ ℝ m4EquivS24S31
    let M : O55Matrix := re (Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1)
    let Minv : O55Matrix := re (Matrix.fromBlocks (pair.1.1⁻¹ : _) 0 0 (pair.2.1⁻¹ : _))
    have hMul : M * Minv = 1 := by
      rw [← map_mul, Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    have hInvMul : Minv * M = 1 := by
      rw [← map_mul, Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    ⟨⟨M, Minv, hMul, hInvMul⟩, by
      change Mᵀ * O55Form * M = O55Form
      rw [← m4EquivS24S31_reindex_form]
      change (re (Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1))ᵀ *
          re (Matrix.fromBlocks (pqForm 2 4) 0 0 (-pqForm 1 3)) *
          re (Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1) =
        re (Matrix.fromBlocks (pqForm 2 4) 0 0 (-pqForm 1 3))
      have hT : (re (Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1))ᵀ =
          re ((Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1)ᵀ) := by
        ext i j; simp [re, Matrix.reindex_apply]
      rw [hT, ← map_mul, ← map_mul]
      congr 1
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      have h1 : pair.1.1.1ᵀ * pqForm 2 4 * pair.1.1.1 = pqForm 2 4 := pair.1.2
      have h2 : pair.2.1.1ᵀ * (-pqForm 1 3) * pair.2.1.1 = -pqForm 1 3 := by
        calc
          pair.2.1.1ᵀ * (-pqForm 1 3) * pair.2.1.1 = -(pair.2.1.1ᵀ * pqForm 1 3 * pair.2.1.1) := by
            noncomm_ring
          _ = -pqForm 1 3 := by rw [pair.2.2]
      rw [h1, h2]⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.reindexAlgEquiv ℝ ℝ m4EquivS24S31
      (Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) ℝ) 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]
  map_mul' a b := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.reindexAlgEquiv ℝ ℝ m4EquivS24S31
        (Matrix.fromBlocks (a.1.1.1 * b.1.1.1) 0 0 (a.2.1.1 * b.2.1.1)) =
      Matrix.reindexAlgEquiv ℝ ℝ m4EquivS24S31 (Matrix.fromBlocks a.1.1.1 0 0 a.2.1.1) *
        Matrix.reindexAlgEquiv ℝ ℝ m4EquivS24S31 (Matrix.fromBlocks b.1.1.1 0 0 b.2.1.1)
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp

theorem embedO24xO13_m4_injective : Function.Injective embedO24xO13_m4 := by
  intro a b hab
  have hM := congrArg (fun x : OrthogonalGroup55 =>
    (Matrix.reindexAlgEquiv ℝ ℝ m4EquivS24S31).symm ((x : GL10) : O55Matrix)) hab
  simp only [embedO24xO13_m4, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.symm_apply_apply] at hM
  have h1 : a.1.1.1 = b.1.1.1 := congrArg Matrix.toBlocks₁₁ hM
  have h2 : a.2.1.1 = b.2.1.1 := congrArg Matrix.toBlocks₂₂ hM
  exact Prod.ext (Subtype.ext (Units.ext h1)) (Subtype.ext (Units.ext h2))

theorem embedO24xO13_m4_range :
    embedO24xO13_m4.range = blockOrthogonalProductSubgroup O55RelativisticSubalgebras.S24 := by
  let e := m4EquivS24S31
  ext g
  constructor
  · rintro ⟨pair, rfl⟩ i j hij
    obtain ⟨s, rfl⟩ := e.surjective i
    obtain ⟨t, rfl⟩ := e.surjective j
    have hs := m4EquivS24S31_mem_S24 s
    have ht := m4EquivS24S31_mem_S24 t
    change (Matrix.reindex e e (Matrix.fromBlocks pair.1.1.1 0 0 pair.2.1.1)) (e s) (e t) = 0
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    rcases s with a | a <;> rcases t with b | b
    · exfalso; rcases hij with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 (ht.mpr rfl)
      · exact h1 (hs.mpr rfl)
    · rfl
    · rfl
    · exfalso; rcases hij with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (hs.mp h1) (by simp)
      · exact absurd (ht.mp h2) (by simp)
  · intro hg
    let M : Matrix (Fin (2 + 4) ⊕ Fin (1 + 3)) (Fin (2 + 4) ⊕ Fin (1 + 3)) ℝ :=
      Matrix.reindex e.symm e.symm ((g : GL10) : O55Matrix)
    let Mi : Matrix (Fin (2 + 4) ⊕ Fin (1 + 3)) (Fin (2 + 4) ⊕ Fin (1 + 3)) ℝ :=
      Matrix.reindex e.symm e.symm (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix)
    have hgi : g⁻¹ ∈ blockOrthogonalProductSubgroup O55RelativisticSubalgebras.S24 :=
      (blockOrthogonalProductSubgroup O55RelativisticSubalgebras.S24).inv_mem hg
    have hM12 : M.toBlocks₁₂ = 0 := by
      ext a b
      exact hg (e (.inl a)) (e (.inr b))
        (Or.inl ⟨(m4EquivS24S31_mem_S24 (.inl a)).mpr rfl,
          fun h => absurd ((m4EquivS24S31_mem_S24 (.inr b)).mp h) (by simp)⟩)
    have hM21 : M.toBlocks₂₁ = 0 := by
      ext a b
      exact hg (e (.inr a)) (e (.inl b))
        (Or.inr ⟨fun h => absurd ((m4EquivS24S31_mem_S24 (.inr a)).mp h) (by simp),
          (m4EquivS24S31_mem_S24 (.inl b)).mpr rfl⟩)
    have hMi12 : Mi.toBlocks₁₂ = 0 := by
      ext a b
      exact hgi (e (.inl a)) (e (.inr b))
        (Or.inl ⟨(m4EquivS24S31_mem_S24 (.inl a)).mpr rfl,
          fun h => absurd ((m4EquivS24S31_mem_S24 (.inr b)).mp h) (by simp)⟩)
    have hMi21 : Mi.toBlocks₂₁ = 0 := by
      ext a b
      exact hgi (e (.inr a)) (e (.inl b))
        (Or.inr ⟨fun h => absurd ((m4EquivS24S31_mem_S24 (.inr a)).mp h) (by simp),
          (m4EquivS24S31_mem_S24 (.inl b)).mpr rfl⟩)
    have hMMi : M * Mi = 1 := by
      rw [show M = (Matrix.reindexAlgEquiv ℝ ℝ e).symm ((g : GL10) : O55Matrix) from rfl,
        show Mi = (Matrix.reindexAlgEquiv ℝ ℝ e).symm (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix)
          from rfl, ← map_mul]
      have hmul : ((g : GL10) : O55Matrix) * (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) = 1 := by
        change ((g : GL10) : O55Matrix) * (((g : GL10)⁻¹ : GL10) : O55Matrix) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hmul, map_one]
    have hMiM : Mi * M = 1 := by
      rw [show M = (Matrix.reindexAlgEquiv ℝ ℝ e).symm ((g : GL10) : O55Matrix) from rfl,
        show Mi = (Matrix.reindexAlgEquiv ℝ ℝ e).symm (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix)
          from rfl, ← map_mul]
      have hmul : (((g⁻¹ : OrthogonalGroup55) : GL10) : O55Matrix) * ((g : GL10) : O55Matrix) = 1 := by
        change (((g : GL10)⁻¹ : GL10) : O55Matrix) * ((g : GL10) : O55Matrix) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hmul, map_one]
    rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks Mi,
      hM12, hM21, hMi12, hMi21, Matrix.fromBlocks_multiply] at hMMi hMiM
    have hA_mul : M.toBlocks₁₁ * Mi.toBlocks₁₁ = 1 := by
      ext a b
      have h := congrFun (congrFun (congrArg Matrix.toBlocks₁₁ hMMi) a) b
      simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using h
    have hA_inv : Mi.toBlocks₁₁ * M.toBlocks₁₁ = 1 := by
      ext a b
      have h := congrFun (congrFun (congrArg Matrix.toBlocks₁₁ hMiM) a) b
      simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using h
    have hB_mul : M.toBlocks₂₂ * Mi.toBlocks₂₂ = 1 := by
      ext a b
      have h := congrFun (congrFun (congrArg Matrix.toBlocks₂₂ hMMi) a) b
      simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using h
    have hB_inv : Mi.toBlocks₂₂ * M.toBlocks₂₂ = 1 := by
      ext a b
      have h := congrFun (congrFun (congrArg Matrix.toBlocks₂₂ hMiM) a) b
      simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using h
    have hMorth : Mᵀ * Matrix.fromBlocks (pqForm 2 4) 0 0 (-pqForm 1 3) * M =
        Matrix.fromBlocks (pqForm 2 4) 0 0 (-pqForm 1 3) := by
      have hg_orth : ((g : GL10) : O55Matrix)ᵀ * O55Form * ((g : GL10) : O55Matrix) = O55Form := g.2
      have hre := congrArg (Matrix.reindexAlgEquiv ℝ ℝ e).symm hg_orth
      rw [map_mul, map_mul] at hre
      have hT : (Matrix.reindexAlgEquiv ℝ ℝ e).symm ((g : GL10) : O55Matrix)ᵀ = Mᵀ := by
        ext s t; rfl
      have hF : (Matrix.reindexAlgEquiv ℝ ℝ e).symm O55Form =
          Matrix.fromBlocks (pqForm 2 4) 0 0 (-pqForm 1 3) := by
        rw [← m4EquivS24S31_reindex_form]
        exact (Matrix.reindexAlgEquiv ℝ ℝ e).symm_apply_apply _
      rw [hT, hF] at hre
      exact hre
    rw [← Matrix.fromBlocks_toBlocks M, hM12, hM21, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hMorth
    have hA_orth : M.toBlocks₁₁ᵀ * pqForm 2 4 * M.toBlocks₁₁ = pqForm 2 4 := by
      simpa using congrArg Matrix.toBlocks₁₁ hMorth
    have hB_orth : M.toBlocks₂₂ᵀ * pqForm 1 3 * M.toBlocks₂₂ = pqForm 1 3 := by
      have h22 := congrArg Matrix.toBlocks₂₂ hMorth
      have h22' := congrArg Neg.neg h22
      simpa [Matrix.mul_neg, Matrix.neg_mul] using h22'
    let A : indefiniteOrthogonalGroup 2 4 := ⟨⟨M.toBlocks₁₁, Mi.toBlocks₁₁, hA_mul, hA_inv⟩, hA_orth⟩
    let B : indefiniteOrthogonalGroup 1 3 := ⟨⟨M.toBlocks₂₂, Mi.toBlocks₂₂, hB_mul, hB_inv⟩, hB_orth⟩
    refine ⟨(A, B), ?_⟩
    apply Subtype.ext
    apply Units.ext
    change Matrix.reindexAlgEquiv ℝ ℝ e (Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂) =
      ((g : GL10) : O55Matrix)
    have hMeq : Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ = M := by
      rw [← hM12, ← hM21]
      exact Matrix.fromBlocks_toBlocks M
    rw [hMeq]
    exact (Matrix.reindexAlgEquiv ℝ ℝ e).apply_symm_apply ((g : GL10) : O55Matrix)

theorem embedO24xO13_noncomm :
    (∃ A B : indefiniteOrthogonalGroup 2 4,
      embedO24xO13 (A, 1) * embedO24xO13 (B, 1) ≠
        embedO24xO13 (B, 1) * embedO24xO13 (A, 1)) ∧
    (∃ C D : indefiniteOrthogonalGroup 1 3,
      embedO24xO13 (1, C) * embedO24xO13 (1, D) ≠
        embedO24xO13 (1, D) * embedO24xO13 (1, C)) := by
  let mkPermMat : ∀ {n : ℕ}, Equiv.Perm (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun σ => Matrix.of (fun i j => if i = σ j then (1 : ℝ) else 0)
  have mkPerm : ∀ (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))),
      (∀ i : Fin (p + q), i.val < p ↔ (σ i).val < p) →
      (mkPermMat σ)ᵀ * pqForm p q * mkPermMat σ = pqForm p q := by
    intro p q σ hpres
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [mkPermMat, Matrix.transpose_apply, Matrix.of_apply, pqForm, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      have hsum : ∀ x : Fin (p + q),
          (∑ x_1 : Fin (p + q), (if x_1 = σ i then (1 : ℝ) else 0) *
            (if x_1 = x then if x_1.val < p then 1 else -1 else 0)) *
            (if x = σ i then (1 : ℝ) else 0) =
          if x = σ i then (if (σ i).val < p then 1 else -1) else 0 := by
        intro x
        rw [Finset.sum_eq_single x (fun k _ hk => by simp [hk]) (by simp)]
        by_cases hx : x = σ i
        · subst hx; simp
        · simp [hx]
      simp_rw [hsum]
      rw [Finset.sum_eq_single (σ i) (fun k _ hk => by simp [hk]) (by simp)]
      by_cases hi : i.val < p
      · simp [hi, (hpres i).mp hi]
      · have hnot : ¬ (σ i).val < p := fun h => hi ((hpres i).mpr h)
        simp [hi, hnot]
    · have h0 : ∀ x : Fin (p + q),
          (∑ x_1 : Fin (p + q), (if x_1 = σ i then (1 : ℝ) else 0) *
            (if x_1 = x then if x_1.val < p then 1 else -1 else 0)) *
            (if x = σ j then (1 : ℝ) else 0) = 0 := by
        intro x
        rw [Finset.sum_eq_single x (fun k _ hk => by simp [hk]) (by simp)]
        by_cases hx : x = σ j
        · subst hx
          have hne : σ j ≠ σ i := fun h => hij (σ.injective h).symm
          simp [hne]
        · simp [hx]
      simp [hij, Ne.symm hij]
  have mkPermInv : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), σ * σ = 1 →
      mkPermMat σ * mkPermMat σ = 1 := by
    intro n σ hσ
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∀ k : Fin n,
        mkPermMat σ i k * mkPermMat σ k j =
          if k = σ j then (if i = σ (σ j) then 1 else 0) else 0 := by
      intro k
      by_cases hk : k = σ j
      · subst hk; simp [mkPermMat]
      · simp [mkPermMat, hk]
    simp_rw [hsum]
    rw [Finset.sum_eq_single (σ j) (fun k _ hk => by simp [hk]) (by simp)]
    have hss : σ (σ j) = j := by
      have h := congrArg (fun f : Equiv.Perm (Fin n) => f j) hσ
      simpa [Equiv.Perm.mul_apply] using h
    simp [hss]
  let A24M : Matrix (Fin (2 + 4)) (Fin (2 + 4)) ℝ :=
    Matrix.diagonal (fun i : Fin 6 => if i = 0 then (-1 : ℝ) else 1)
  let B24M : Matrix (Fin (2 + 4)) (Fin (2 + 4)) ℝ := mkPermMat (Equiv.swap (0 : Fin 6) 1)
  have hA24_inv : A24M * A24M = 1 := by
    ext i j
    simp only [A24M, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  have hA24_orth : A24Mᵀ * pqForm 2 4 * A24M = pqForm 2 4 := by
    dsimp [A24M, pqForm]
    rw [Matrix.diagonal_transpose]
    simp only [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs <;> norm_num
  have hB24_inv : B24M * B24M = 1 :=
    mkPermInv (Equiv.swap 0 1) (Equiv.swap_mul_self 0 1)
  have hB24_orth : B24Mᵀ * pqForm 2 4 * B24M = pqForm 2 4 :=
    mkPerm 2 4 (Equiv.swap 0 1) (by intro i; fin_cases i <;> decide)
  let A24 : indefiniteOrthogonalGroup 2 4 := ⟨⟨A24M, A24M, hA24_inv, hA24_inv⟩, hA24_orth⟩
  let B24 : indefiniteOrthogonalGroup 2 4 := ⟨⟨B24M, B24M, hB24_inv, hB24_inv⟩, hB24_orth⟩
  let C13M : Matrix (Fin (1 + 3)) (Fin (1 + 3)) ℝ :=
    Matrix.diagonal (fun i : Fin 4 => if i = 1 then (-1 : ℝ) else 1)
  let D13M : Matrix (Fin (1 + 3)) (Fin (1 + 3)) ℝ := mkPermMat (Equiv.swap (1 : Fin 4) 2)
  have hC13_inv : C13M * C13M = 1 := by
    ext i j
    simp only [C13M, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  have hC13_orth : C13Mᵀ * pqForm 1 3 * C13M = pqForm 1 3 := by
    dsimp [C13M, pqForm]
    rw [Matrix.diagonal_transpose]
    simp only [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs <;> norm_num
  have hD13_inv : D13M * D13M = 1 :=
    mkPermInv (Equiv.swap 1 2) (Equiv.swap_mul_self 1 2)
  have hD13_orth : D13Mᵀ * pqForm 1 3 * D13M = pqForm 1 3 :=
    mkPerm 1 3 (Equiv.swap 1 2) (by intro i; fin_cases i <;> decide)
  let C13 : indefiniteOrthogonalGroup 1 3 := ⟨⟨C13M, C13M, hC13_inv, hC13_inv⟩, hC13_orth⟩
  let D13 : indefiniteOrthogonalGroup 1 3 := ⟨⟨D13M, D13M, hD13_inv, hD13_inv⟩, hD13_orth⟩
  refine ⟨⟨A24, B24, ?_⟩, ⟨C13, D13, ?_⟩⟩
  · intro hcomm
    rw [← map_mul, ← map_mul] at hcomm
    have hinj := embedO24xO13_injective hcomm
    have hAB := congrArg (fun p => p.1.1.1) hinj
    have h01 := congrFun (congrFun hAB 0) 1
    change (A24M * B24M) 0 1 = (B24M * A24M) 0 1 at h01
    have hsw : Equiv.swap (0 : Fin 6) 1 1 = 0 := by decide
    have hsw0 : Equiv.swap (0 : Fin 6) 1 0 = 1 := by decide
    dsimp [A24M, B24M] at h01
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h01
    simp [mkPermMat, hsw, hsw0] at h01
    norm_num at h01
  · intro hcomm
    rw [← map_mul, ← map_mul] at hcomm
    have hinj := embedO24xO13_injective hcomm
    have hCD := congrArg (fun p => p.2.1.1) hinj
    have h12 := congrFun (congrFun hCD 1) 2
    change (C13M * D13M) 1 2 = (D13M * C13M) 1 2 at h12
    have hsw : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
    have hsw1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
    dsimp [C13M, D13M] at h12
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h12
    simp [mkPermMat, hsw, hsw1] at h12
    norm_num at h12

/-! ## Part 3 (R3.c3): Weyl Groups `W(D_5)` and `W(B_5)` inside `O(5, 5)` -/

/-- `5 × 5` permutation matrix sending `e_j ↦ e_{σ j}`. -/
def permMat5 (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => if i = σ j then 1 else 0

/-- `5 × 5` diagonal sign matrix `diag(ε_0, ..., ε_4)`. -/
def signDiag5 (ε : Fin 5 → ℤˣ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal (fun k => ((ε k : ℤ) : ℝ))

theorem permMat5_one : permMat5 1 = 1 := by
  ext i j
  rfl

theorem permMat5_mul (σ τ : Equiv.Perm (Fin 5)) :
    permMat5 (σ * τ) = permMat5 σ * permMat5 τ := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum : ∀ k : Fin 5, permMat5 σ i k * permMat5 τ k j =
      if k = τ j then (if i = σ (τ j) then 1 else 0) else 0 := by
    intro k
    by_cases hk : k = τ j
    · subst hk; simp [permMat5]
    · simp [permMat5, hk]
  simp_rw [hsum]
  rw [Finset.sum_eq_single (τ j) (fun k _ hk => by simp [hk]) (by simp)]
  simp only [↓reduceIte]
  rfl

theorem permMat5_transpose (σ : Equiv.Perm (Fin 5)) :
    (permMat5 σ)ᵀ = permMat5 σ⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permMat5]
  have h : (σ⁻¹ : Equiv.Perm (Fin 5)) j = i ↔ j = σ i := Equiv.Perm.inv_eq_iff_eq
  have h2 : i = (σ⁻¹ : Equiv.Perm (Fin 5)) j ↔ j = σ i := by rw [eq_comm, h]
  by_cases hc : j = σ i
  · rw [if_pos hc, if_pos (h2.mpr hc)]
  · rw [if_neg hc, if_neg (mt h2.mp hc)]

theorem permMat5_transpose_mul_self (σ : Equiv.Perm (Fin 5)) :
    (permMat5 σ)ᵀ * permMat5 σ = 1 := by
  rw [permMat5_transpose, ← permMat5_mul, inv_mul_cancel, permMat5_one]

theorem permMat5_mul_transpose (σ : Equiv.Perm (Fin 5)) :
    permMat5 σ * (permMat5 σ)ᵀ = 1 := by
  rw [permMat5_transpose, ← permMat5_mul, mul_inv_cancel, permMat5_one]

theorem permMat5_det (σ : Equiv.Perm (Fin 5)) :
    (permMat5 σ).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  have hsub : permMat5 σ = (1 : Matrix (Fin 5) (Fin 5) ℝ).submatrix ⇑(σ⁻¹) id := by
    ext i j
    simp only [permMat5, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have h : (σ⁻¹ : Equiv.Perm (Fin 5)) i = j ↔ i = σ j :=
      Equiv.Perm.inv_eq_iff_eq
    change (if i = σ j then (1 : ℝ) else 0) = if (σ⁻¹ : Equiv.Perm (Fin 5)) i = j then 1 else 0
    by_cases h1 : i = σ j
    · rw [if_pos h1, if_pos (h.mpr h1)]
    · rw [if_neg h1, if_neg (mt h.mp h1)]
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one, Equiv.Perm.sign_inv]

theorem signDiag5_one : signDiag5 1 = 1 := by
  ext i j
  simp [signDiag5, Matrix.diagonal_apply, Matrix.one_apply]

theorem signDiag5_mul (ε₁ ε₂ : Fin 5 → ℤˣ) :
    signDiag5 (ε₁ * ε₂) = signDiag5 ε₁ * signDiag5 ε₂ := by
  rw [signDiag5, signDiag5, signDiag5, Matrix.diagonal_mul_diagonal]
  ext i j
  simp

theorem signDiag5_sq (ε : Fin 5 → ℤˣ) :
    signDiag5 ε * signDiag5 ε = 1 := by
  rw [← signDiag5_mul]
  have hsq : ε * ε = 1 := by
    ext k
    rcases Int.units_eq_one_or (ε k) with hk | hk <;> simp [hk]
  rw [hsq, signDiag5_one]

theorem signDiag5_transpose (ε : Fin 5 → ℤˣ) :
    (signDiag5 ε)ᵀ = signDiag5 ε := by
  simp [signDiag5]

theorem signDiag5_det (ε : Fin 5 → ℤˣ) :
    (signDiag5 ε).det = ∏ k : Fin 5, ((ε k : ℤ) : ℝ) := by
  simp [signDiag5, Matrix.det_diagonal]

theorem permMat5_mul_signDiag5 (σ : Equiv.Perm (Fin 5)) (ε : Fin 5 → ℤˣ) :
    permMat5 σ * signDiag5 ε = signDiag5 (fun k => ε (σ.symm k)) * permMat5 σ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∀ k : Fin 5, permMat5 σ i k * signDiag5 ε k j =
      if k = j then (if i = σ j then ((ε j : ℤ) : ℝ) else 0) else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp [permMat5, signDiag5, Matrix.diagonal_apply]
    · simp [signDiag5, Matrix.diagonal_apply, hk]
  have hR : ∀ k : Fin 5, signDiag5 (fun x => ε (σ.symm x)) i k * permMat5 σ k j =
      if k = i then (if i = σ j then ((ε (σ.symm i) : ℤ) : ℝ) else 0) else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [permMat5, signDiag5, Matrix.diagonal_apply]
    · simp [signDiag5, Matrix.diagonal_apply, hk, Ne.symm hk]
  simp_rw [hL, hR]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp),
    Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp only [↓reduceIte]
  by_cases hij : i = σ j
  · subst hij; simp
  · simp [hij]

/-- Permutation conjugation action `Equiv.Perm (Fin 5) →* MulAut (Fin 5 → ℤˣ)`. -/
def permSignAction : Equiv.Perm (Fin 5) →* MulAut (Fin 5 → ℤˣ) where
  toFun σ :=
    { toFun := fun ε k => ε (σ.symm k)
      invFun := fun ε k => ε (σ k)
      left_inv := fun ε => by ext k; simp
      right_inv := fun ε => by ext k; simp
      map_mul' := fun _ _ => by ext k; rfl }
  map_one' := by ext ε k; rfl
  map_mul' σ τ := by ext ε k; simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply]

/-- Abstract hyperoctahedral group `W(B_5) = (ℤˣ)^5 ⋊ S_5`. -/
@[reducible] def WeylB5 : Type :=
  (Fin 5 → ℤˣ) ⋊[permSignAction] Equiv.Perm (Fin 5)

instance : Fintype WeylB5 :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- Sign-product parity homomorphism `W(B_5) →* ℤˣ`. -/
def weylB5Parity : WeylB5 →* ℤˣ where
  toFun w := ∏ k : Fin 5, w.left k
  map_one' := by simp
  map_mul' w₁ w₂ := by
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp w₁.right.symm (fun k => w₂.left k)

/-- Abstract even-sign Weyl group `W(D_5)` as `ker weylB5Parity`. -/
def WeylD5Abs : Subgroup WeylB5 :=
  weylB5Parity.ker

instance : Fintype WeylD5Abs :=
  Fintype.ofFinite WeylD5Abs

theorem weylB5_card : Fintype.card WeylB5 = 3840 := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod,
    Fintype.card_pi, Fintype.card_perm]
  norm_num

theorem weylB5Parity_surjective : Function.Surjective weylB5Parity := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine ⟨1, by simp⟩
  · refine ⟨SemidirectProduct.inl (fun k : Fin 5 => if k = 0 then (-1 : ℤˣ) else 1), ?_⟩
    simp [weylB5Parity, Fin.prod_univ_five]

theorem weylD5Abs_index : WeylD5Abs.index = 2 := by
  rw [WeylD5Abs, Subgroup.index_ker, MonoidHom.range_eq_top.mpr weylB5Parity_surjective]
  simp [Nat.card_eq_fintype_card]

theorem weylD5Abs_card : Fintype.card WeylD5Abs = 1920 := by
  have h := WeylD5Abs.card_mul_index
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, weylB5_card, weylD5Abs_index] at h
  omega

/-- Split `(5, 5)` matrix realization of `W(B_5)` using the odd-rank cocycle
`s = Equiv.Perm.sign w.right` multiplying both `5 × 5` blocks so that `W(D_5) ≤ SO_0(5, 5)`. -/
def weylB5SplitMat (w : WeylB5) : Mat55 :=
  let s : ℝ := ((Equiv.Perm.sign w.right : ℤ) : ℝ)
  Matrix.fromBlocks (s • permMat5 w.right) 0 0 (s • (signDiag5 w.left * permMat5 w.right))

theorem weylB5SplitMat_one : weylB5SplitMat 1 = (1 : Mat55) := by
  simp [weylB5SplitMat, permMat5_one, signDiag5_one, Matrix.fromBlocks_one]

theorem weylB5SplitMat_mul (w₁ w₂ : WeylB5) :
    weylB5SplitMat (w₁ * w₂) = weylB5SplitMat w₁ * weylB5SplitMat w₂ := by
  let s₁ : ℝ := ((Equiv.Perm.sign w₁.right : ℤ) : ℝ)
  let s₂ : ℝ := ((Equiv.Perm.sign w₂.right : ℤ) : ℝ)
  have hs : ((Equiv.Perm.sign (w₁ * w₂).right : ℤ) : ℝ) = s₁ * s₂ := by
    change ((Equiv.Perm.sign (w₁.right * w₂.right) : ℤ) : ℝ) = s₁ * s₂
    rw [map_mul, Units.val_mul, Int.cast_mul]
  have hblock11 : (s₁ * s₂) • permMat5 (w₁.right * w₂.right) =
      (s₁ • permMat5 w₁.right) * (s₂ • permMat5 w₂.right) := by
    rw [permMat5_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hblock22 : (s₁ * s₂) • (signDiag5 (w₁ * w₂).left * permMat5 (w₁.right * w₂.right)) =
      (s₁ • (signDiag5 w₁.left * permMat5 w₁.right)) *
        (s₂ • (signDiag5 w₂.left * permMat5 w₂.right)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    change signDiag5 (w₁.left * permSignAction w₁.right w₂.left) *
        permMat5 (w₁.right * w₂.right) =
      (signDiag5 w₁.left * permMat5 w₁.right) * (signDiag5 w₂.left * permMat5 w₂.right)
    rw [signDiag5_mul, permMat5_mul]
    calc
      (signDiag5 w₁.left * signDiag5 (permSignAction w₁.right w₂.left)) *
          (permMat5 w₁.right * permMat5 w₂.right)
          = signDiag5 w₁.left * (signDiag5 (fun k => w₂.left (w₁.right.symm k)) *
              permMat5 w₁.right) * permMat5 w₂.right := by noncomm_ring
      _ = signDiag5 w₁.left * (permMat5 w₁.right * signDiag5 w₂.left) * permMat5 w₂.right := by
            rw [permMat5_mul_signDiag5]
      _ = (signDiag5 w₁.left * permMat5 w₁.right) * (signDiag5 w₂.left * permMat5 w₂.right) := by
            noncomm_ring
  change Matrix.fromBlocks (((Equiv.Perm.sign (w₁ * w₂).right : ℤ) : ℝ) • permMat5 (w₁.right * w₂.right))
      0 0 (((Equiv.Perm.sign (w₁ * w₂).right : ℤ) : ℝ) •
        (signDiag5 (w₁ * w₂).left * permMat5 (w₁.right * w₂.right))) =
    Matrix.fromBlocks (s₁ • permMat5 w₁.right) 0 0 (s₁ • (signDiag5 w₁.left * permMat5 w₁.right)) *
      Matrix.fromBlocks (s₂ • permMat5 w₂.right) 0 0 (s₂ • (signDiag5 w₂.left * permMat5 w₂.right))
  rw [hs, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hblock11, hblock22]

theorem weylB5SplitMat_orth (w : WeylB5) :
    (weylB5SplitMat w)ᵀ * splitMetric * weylB5SplitMat w = splitMetric := by
  let s : ℝ := ((Equiv.Perm.sign w.right : ℤ) : ℝ)
  have hs2 : s * s = 1 := by
    dsimp [s]
    rcases Int.units_eq_one_or (Equiv.Perm.sign w.right) with h | h <;> simp [h]
  have h11 : (s • permMat5 w.right)ᵀ * (s • permMat5 w.right) = 1 := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, one_smul,
      permMat5_transpose_mul_self]
  have h22 : (s • (signDiag5 w.left * permMat5 w.right))ᵀ *
      (s • (signDiag5 w.left * permMat5 w.right)) = 1 := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, one_smul,
      Matrix.transpose_mul, signDiag5_transpose]
    calc
      ((permMat5 w.right)ᵀ * signDiag5 w.left) * (signDiag5 w.left * permMat5 w.right)
          = (permMat5 w.right)ᵀ * (signDiag5 w.left * signDiag5 w.left) * permMat5 w.right := by
            noncomm_ring
      _ = (permMat5 w.right)ᵀ * permMat5 w.right := by rw [signDiag5_sq, mul_one]
      _ = 1 := permMat5_transpose_mul_self w.right
  rw [weylB5SplitMat, splitMetric, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_zero]
  rw [h11, h22]

/-- Embed `W(B_5)` into `GL10`. -/
def weylB5ToGL10 (w : WeylB5) : GL10 :=
  ⟨mat55EquivO55Matrix (weylB5SplitMat w),
    mat55EquivO55Matrix (weylB5SplitMat w⁻¹),
    by rw [← map_mul, ← weylB5SplitMat_mul, mul_inv_cancel, weylB5SplitMat_one, map_one],
    by rw [← map_mul, ← weylB5SplitMat_mul, inv_mul_cancel, weylB5SplitMat_one, map_one]⟩

/-- Group embedding `W(B_5) →* OrthogonalGroup55`. -/
def weylB5ToO55 : WeylB5 →* OrthogonalGroup55 where
  toFun w := ⟨weylB5ToGL10 w, (mem_OrthogonalGroup55_iff_splitMetric (weylB5ToGL10 w)).mpr (by
    have hw : gl10ToSplitMat (weylB5ToGL10 w) = weylB5SplitMat w := by
      change mat55EquivO55Matrix.symm (mat55EquivO55Matrix (weylB5SplitMat w)) = weylB5SplitMat w
      simp
    rw [hw]
    exact weylB5SplitMat_orth w)⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change mat55EquivO55Matrix (weylB5SplitMat 1) = 1
    rw [weylB5SplitMat_one, map_one]
  map_mul' w₁ w₂ := by
    apply Subtype.ext
    apply Units.ext
    change mat55EquivO55Matrix (weylB5SplitMat (w₁ * w₂)) =
      mat55EquivO55Matrix (weylB5SplitMat w₁) * mat55EquivO55Matrix (weylB5SplitMat w₂)
    rw [weylB5SplitMat_mul, map_mul]

theorem gl10ToSplitMat_weylB5ToO55 (w : WeylB5) :
    gl10ToSplitMat (weylB5ToO55 w).1 = weylB5SplitMat w := by
  change mat55EquivO55Matrix.symm (mat55EquivO55Matrix (weylB5SplitMat w)) = weylB5SplitMat w
  simp

theorem weylB5ToO55_injective : Function.Injective weylB5ToO55 := by
  intro w₁ w₂ hw
  have h12 : w₁⁻¹ * w₂ = 1 → w₁ = w₂ := fun h => inv_mul_eq_one.mp h
  apply h12
  let w : WeylB5 := w₁⁻¹ * w₂
  have hw1 : weylB5ToO55 w = 1 := by
    rw [map_mul, map_inv, hw, inv_mul_cancel]
  have hmat : weylB5SplitMat w = 1 := by
    have := congrArg (fun g : OrthogonalGroup55 => gl10ToSplitMat g.1) hw1
    rw [gl10ToSplitMat_weylB5ToO55, show gl10ToSplitMat (1 : OrthogonalGroup55).1 = 1 from
      gl10ToSplitMat_one] at this
    exact this
  have h11 : ((Equiv.Perm.sign w.right : ℤ) : ℝ) • permMat5 w.right = 1 := by
    have ht := congrArg Matrix.toBlocks₁₁ hmat
    ext i j
    have hij := congrFun (congrFun ht i) j
    simpa [weylB5SplitMat, Matrix.toBlocks₁₁, Matrix.one_apply] using hij
  have h22 : ((Equiv.Perm.sign w.right : ℤ) : ℝ) • (signDiag5 w.left * permMat5 w.right) = 1 := by
    have ht := congrArg Matrix.toBlocks₂₂ hmat
    ext i j
    have hij := congrFun (congrFun ht i) j
    simpa [weylB5SplitMat, Matrix.toBlocks₂₂, Matrix.one_apply] using hij
  have hs : ((Equiv.Perm.sign w.right : ℤ) : ℝ) = 1 := by
    have hent := congrFun (congrFun h11 (w.right 0)) 0
    simp only [Matrix.smul_apply, smul_eq_mul, permMat5, ↓reduceIte, mul_one,
      Matrix.one_apply] at hent
    rcases Int.units_eq_one_or (Equiv.Perm.sign w.right) with h | h
    · simp [h]
    · simp [h] at hent
      split_ifs at hent <;> norm_num at hent
  have hperm : permMat5 w.right = 1 := by simpa [hs, one_smul] using h11
  have hright : w.right = 1 := by
    refine Equiv.Perm.ext fun k => ?_
    have hent := congrFun (congrFun hperm (w.right k)) k
    simp only [permMat5, ↓reduceIte, Matrix.one_apply] at hent
    by_cases hk : w.right k = k
    · exact hk
    · simp [hk] at hent
  have hdiag : signDiag5 w.left = 1 := by
    simpa [hs, hperm, one_smul, mul_one] using h22
  have hleft : w.left = 1 := by
    refine funext fun k => ?_
    have hent := congrFun (congrFun hdiag k) k
    simp only [signDiag5, Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply] at hent
    exact Units.ext (Int.cast_injective (α := ℝ) (by simpa using hent))
  exact SemidirectProduct.ext hleft hright

theorem detPlus55_weylB5ToO55 (w : WeylB5) :
    detPlus55 (weylB5ToO55 w) = 1 := by
  change signUnit (block11 (weylB5ToO55 w)).det = 1
  have hb11 : block11 (weylB5ToO55 w) =
      ((Equiv.Perm.sign w.right : ℤ) : ℝ) • permMat5 w.right := by
    rw [block11, gl10ToSplitMat_weylB5ToO55, weylB5SplitMat]
    simp
  rw [hb11, Matrix.det_smul, Fintype.card_fin, permMat5_det]
  change signUnit (((Equiv.Perm.sign w.right : ℤ) : ℝ) ^ 5 *
    ((Equiv.Perm.sign w.right : ℤ) : ℝ)) = 1
  have hval : ((Equiv.Perm.sign w.right : ℤ) : ℝ) ^ 5 *
      ((Equiv.Perm.sign w.right : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign w.right) with h | h <;> simp [h] <;> norm_num
  rw [hval]
  exact signUnit_pos one_pos

theorem detMinus55_weylB5ToO55 (w : WeylB5) :
    detMinus55 (weylB5ToO55 w) = weylB5Parity w := by
  change signUnit (block22 (weylB5ToO55 w)).det = weylB5Parity w
  have hb22 : block22 (weylB5ToO55 w) =
      ((Equiv.Perm.sign w.right : ℤ) : ℝ) • (signDiag5 w.left * permMat5 w.right) := by
    rw [block22, gl10ToSplitMat_weylB5ToO55, weylB5SplitMat]
    simp
  rw [hb22, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, signDiag5_det, permMat5_det]
  have hs6 : ((Equiv.Perm.sign w.right : ℤ) : ℝ) ^ 5 *
      ((Equiv.Perm.sign w.right : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign w.right) with h | h <;> simp [h] <;> norm_num
  have hdet : ((Equiv.Perm.sign w.right : ℤ) : ℝ) ^ 5 *
      ((∏ k : Fin 5, ((w.left k : ℤ) : ℝ)) * ((Equiv.Perm.sign w.right : ℤ) : ℝ)) =
      ((weylB5Parity w : ℤ) : ℝ) := by
    calc
      ((Equiv.Perm.sign w.right : ℤ) : ℝ) ^ 5 *
          ((∏ k : Fin 5, ((w.left k : ℤ) : ℝ)) * ((Equiv.Perm.sign w.right : ℤ) : ℝ))
          = (((Equiv.Perm.sign w.right : ℤ) : ℝ) ^ 5 *
              ((Equiv.Perm.sign w.right : ℤ) : ℝ)) *
              (∏ k : Fin 5, ((w.left k : ℤ) : ℝ)) := by ring
      _ = ∏ k : Fin 5, ((w.left k : ℤ) : ℝ) := by rw [hs6, one_mul]
      _ = ((weylB5Parity w : ℤ) : ℝ) := by
            simp [weylB5Parity, Int.cast_prod]
  rw [hdet]
  rcases Int.units_eq_one_or (weylB5Parity w) with h | h
  · simp [h]
  · simp [h]

/-- Hyperoctahedral Weyl subgroup `W(B_5)` inside `OrthogonalGroup55`. -/
def W_B5 : Subgroup OrthogonalGroup55 :=
  weylB5ToO55.range

/-- Even-sign Weyl subgroup `W(D_5)` inside `OrthogonalGroup55`. -/
def W_D5 : Subgroup OrthogonalGroup55 :=
  (weylB5ToO55.comp WeylD5Abs.subtype).range

theorem W_D5_le_W_B5 : W_D5 ≤ W_B5 := by
  rintro g ⟨w, rfl⟩
  exact ⟨w.1, rfl⟩

theorem W_B5_le_K_O5xO5 : W_B5 ≤ K_O5xO5 := by
  rintro g ⟨w, rfl⟩
  rw [mem_K_O5xO5_iff, block12, block21, gl10ToSplitMat_weylB5ToO55, weylB5SplitMat]
  simp

theorem W_D5_le_K_SO5xSO5 : W_D5 ≤ K_SO5xSO5 := by
  rintro g ⟨⟨w, hw⟩, rfl⟩
  have hK : weylB5ToO55 w ∈ K_O5xO5 := W_B5_le_K_O5xO5 ⟨w, rfl⟩
  have hb12 : block12 (weylB5ToO55 w) = 0 := ((mem_K_O5xO5_iff _).mp hK).1
  have hb21 : block21 (weylB5ToO55 w) = 0 := ((mem_K_O5xO5_iff _).mp hK).2
  have hb11 : (block11 (weylB5ToO55 w)).det = 1 := by
    have hb : block11 (weylB5ToO55 w) =
        ((Equiv.Perm.sign w.right : ℤ) : ℝ) • permMat5 w.right := by
      rw [block11, gl10ToSplitMat_weylB5ToO55, weylB5SplitMat]; simp
    rw [hb, Matrix.det_smul, Fintype.card_fin, permMat5_det]
    rcases Int.units_eq_one_or (Equiv.Perm.sign w.right) with h | h <;> simp [h] <;> norm_num
  have hb22 : (block22 (weylB5ToO55 w)).det = 1 := by
    have hb : block22 (weylB5ToO55 w) =
        ((Equiv.Perm.sign w.right : ℤ) : ℝ) • (signDiag5 w.left * permMat5 w.right) := by
      rw [block22, gl10ToSplitMat_weylB5ToO55, weylB5SplitMat]; simp
    rw [hb, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, signDiag5_det, permMat5_det]
    have hpar : (∏ k : Fin 5, ((w.left k : ℤ) : ℝ)) = 1 := by
      have hmem : weylB5Parity w = 1 := MonoidHom.mem_ker.mp hw
      have hprod : ((weylB5Parity w : ℤ) : ℝ) = 1 := by rw [hmem]; simp
      simpa [weylB5Parity, Int.cast_prod] using hprod
    rw [hpar, one_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign w.right) with h | h <;> simp [h] <;> norm_num
  exact (mem_K_SO5xSO5_iff _).mpr ⟨hb12, hb21, hb11, hb22⟩

theorem W_D5_le_SO0_55 : W_D5 ≤ SO0_55 :=
  le_trans W_D5_le_K_SO5xSO5 K_SO5xSO5_le_SO0_55

theorem W_D5_eq_W_B5_inf_SO0_55 : W_D5 = W_B5 ⊓ SO0_55 := by
  refine le_antisymm (le_inf W_D5_le_W_B5 W_D5_le_SO0_55) ?_
  rintro g ⟨⟨w, rfl⟩, hSO0⟩
  have hpar : weylB5Parity w = 1 := by
    rw [← detMinus55_weylB5ToO55 w]
    exact congrArg Prod.snd (MonoidHom.mem_ker.mp hSO0)
  exact ⟨⟨w, MonoidHom.mem_ker.mpr hpar⟩, rfl⟩

theorem W_D5_eq_W_B5_inf_specialOrthogonal55 : W_D5 = W_B5 ⊓ specialOrthogonal55 := by
  refine le_antisymm (le_inf W_D5_le_W_B5 (le_trans W_D5_le_SO0_55 SO0_55_le_specialOrthogonal55)) ?_
  rintro g ⟨⟨w, rfl⟩, hSO⟩
  have hdet : detPlus55 (weylB5ToO55 w) = detMinus55 (weylB5ToO55 w) :=
    (mem_specialOrthogonal55_iff_detPlus_eq_detMinus _).mp hSO
  rw [detPlus55_weylB5ToO55, detMinus55_weylB5ToO55] at hdet
  exact ⟨⟨w, MonoidHom.mem_ker.mpr hdet.symm⟩, rfl⟩

theorem W_D5_eq_W_B5_inf_K_SO5xSO5 : W_D5 = W_B5 ⊓ K_SO5xSO5 :=
  le_antisymm (le_inf W_D5_le_W_B5 W_D5_le_K_SO5xSO5)
    (W_D5_eq_W_B5_inf_SO0_55 ▸ inf_le_inf_left W_B5 K_SO5xSO5_le_SO0_55)

theorem W_D5_lt_W_B5 : W_D5 < W_B5 := by
  refine lt_of_le_of_ne W_D5_le_W_B5 ?_
  intro heq
  let w : WeylB5 := SemidirectProduct.inl (fun k : Fin 5 => if k = 0 then (-1 : ℤˣ) else 1)
  have hmem : weylB5ToO55 w ∈ W_B5 := ⟨w, rfl⟩
  rw [← heq] at hmem
  have hSO : weylB5ToO55 w ∈ SO0_55 := W_D5_le_SO0_55 hmem
  have hminus : detMinus55 (weylB5ToO55 w) = 1 := congrArg Prod.snd (MonoidHom.mem_ker.mp hSO)
  rw [detMinus55_weylB5ToO55] at hminus
  have hpar : weylB5Parity w = -1 := by
    simp [w, weylB5Parity, Fin.prod_univ_five]
  rw [hpar] at hminus
  exact absurd hminus (by decide)

/-- Group isomorphism `WeylB5 ≃* W_B5`. -/
def weylB5_mulEquiv_W_B5 : WeylB5 ≃* W_B5 :=
  rangeMulEquiv weylB5ToO55 weylB5ToO55_injective

instance : Fintype W_B5 :=
  Fintype.ofEquiv WeylB5 weylB5_mulEquiv_W_B5.toEquiv

/-- Group isomorphism `WeylD5Abs ≃* W_D5`. -/
def weylD5Abs_mulEquiv_W_D5 : WeylD5Abs ≃* W_D5 :=
  rangeMulEquiv (weylB5ToO55.comp WeylD5Abs.subtype)
    (weylB5ToO55_injective.comp Subtype.coe_injective)

instance : Fintype W_D5 :=
  Fintype.ofEquiv WeylD5Abs weylD5Abs_mulEquiv_W_D5.toEquiv

theorem W_B5_card : Fintype.card W_B5 = 3840 := by
  rw [← Fintype.card_congr weylB5_mulEquiv_W_B5.toEquiv, weylB5_card]

theorem W_D5_card : Fintype.card W_D5 = 1920 := by
  rw [← Fintype.card_congr weylD5Abs_mulEquiv_W_D5.toEquiv, weylD5Abs_card]

theorem W_D5_index_in_W_B5 : (W_D5.subgroupOf W_B5).index = 2 := by
  let φ : W_B5 →* ℤˣ := detMinus55.comp W_B5.subtype
  have hker : φ.ker = W_D5.subgroupOf W_B5 := by
    ext ⟨g, hg⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    change detMinus55 g = 1 ↔ g ∈ W_D5
    rcases hg with ⟨w, rfl⟩
    rw [detMinus55_weylB5ToO55, W_D5_eq_W_B5_inf_SO0_55]
    constructor
    · intro hpar
      refine ⟨⟨w, rfl⟩, ?_⟩
      refine Prod.ext (detPlus55_weylB5ToO55 w) ?_
      change detMinus55 (weylB5ToO55 w) = 1
      rw [detMinus55_weylB5ToO55]
      exact hpar
    · rintro ⟨_, hSO⟩
      have h2 : detMinus55 (weylB5ToO55 w) = 1 := congrArg Prod.snd (MonoidHom.mem_ker.mp hSO)
      rwa [detMinus55_weylB5ToO55] at h2
  have hsurj : Function.Surjective φ := by
    intro u
    obtain ⟨w, hw⟩ := weylB5Parity_surjective u
    refine ⟨⟨weylB5ToO55 w, ⟨w, rfl⟩⟩, ?_⟩
    change detMinus55 (weylB5ToO55 w) = u
    rw [detMinus55_weylB5ToO55, hw]
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
  simp [Nat.card_eq_fintype_card]

/-- `W_D5` viewed as a subgroup of `SO0_55` (for M6b). -/
def W_D5_subgroupOf_SO0 : Subgroup SO0_55 :=
  W_D5.subgroupOf SO0_55

/-- `W_D5` viewed as a subgroup of `K_SO5xSO5` (for M6b). -/
def W_D5_subgroupOf_K_SO5xSO5 : Subgroup K_SO5xSO5 :=
  W_D5.subgroupOf K_SO5xSO5

/-- Group isomorphism `WeylD5Abs ≃* W_D5_subgroupOf_SO0`. -/
def weylD5Abs_mulEquiv_W_D5_subgroupOf_SO0 : WeylD5Abs ≃* W_D5_subgroupOf_SO0 :=
  weylD5Abs_mulEquiv_W_D5.trans
    { toFun := fun x => ⟨⟨x.1, W_D5_le_SO0_55 x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }

instance : Fintype W_D5_subgroupOf_SO0 :=
  Fintype.ofEquiv WeylD5Abs weylD5Abs_mulEquiv_W_D5_subgroupOf_SO0.toEquiv

/-- Group isomorphism `WeylD5Abs ≃* W_D5_subgroupOf_K_SO5xSO5`. -/
def weylD5Abs_mulEquiv_W_D5_subgroupOf_K_SO5xSO5 : WeylD5Abs ≃* W_D5_subgroupOf_K_SO5xSO5 :=
  weylD5Abs_mulEquiv_W_D5.trans
    { toFun := fun x => ⟨⟨x.1, W_D5_le_K_SO5xSO5 x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }

instance : Fintype W_D5_subgroupOf_K_SO5xSO5 :=
  Fintype.ofEquiv WeylD5Abs weylD5Abs_mulEquiv_W_D5_subgroupOf_K_SO5xSO5.toEquiv

theorem W_D5_subgroupOf_SO0_card : Fintype.card W_D5_subgroupOf_SO0 = 1920 := by
  rw [← Fintype.card_congr weylD5Abs_mulEquiv_W_D5_subgroupOf_SO0.toEquiv, weylD5Abs_card]

theorem W_D5_subgroupOf_K_SO5xSO5_card : Fintype.card W_D5_subgroupOf_K_SO5xSO5 = 1920 := by
  rw [← Fintype.card_congr weylD5Abs_mulEquiv_W_D5_subgroupOf_K_SO5xSO5.toEquiv, weylD5Abs_card]

/-! ### 3.1 Cross-Module Bridges: `Cl55WittLieRouting`, `AnyonTypeDParameterCount`, `O55CartanClassification` -/

private def unitsIntEquivBool : ℤˣ ≃ Bool where
  toFun u := decide (u = (-1 : ℤˣ))
  invFun b := if b then (-1 : ℤˣ) else 1
  left_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv b := by
    cases b <;> decide

/-- Equivalence between `WeylB5` and `Cl55WittLieRouting.SignedModeWeylLabel`. -/
def weylB5EquivSignedModeWeylLabel : WeylB5 ≃ SignedModeWeylLabel :=
  SemidirectProduct.equivProd.trans
    ((Equiv.piCongrRight (fun _ => unitsIntEquivBool)).prodCongr (Equiv.refl _))

/-- Action of `WeylB5` on `Cl55WittLieRouting.Weight = Fin 5 → ℤ`. -/
def weylB5ActWeight (w : WeylB5) (v : Weight) : Weight :=
  fun k => (w.left k : ℤ) * v (w.right.symm k)

theorem weylB5ActWeight_one (v : Weight) : weylB5ActWeight 1 v = v := by
  ext k
  simp [weylB5ActWeight, Equiv.Perm.one_def]

theorem weylB5ActWeight_mul (w₁ w₂ : WeylB5) (v : Weight) :
    weylB5ActWeight (w₁ * w₂) v = weylB5ActWeight w₁ (weylB5ActWeight w₂ v) := by
  ext k
  simp only [weylB5ActWeight, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    Pi.mul_apply, Units.val_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  change (w₁.left k : ℤ) * (w₂.left (w₁.right.symm k) : ℤ) *
      v (w₂.right.symm (w₁.right.symm k)) =
    (w₁.left k : ℤ) * ((w₂.left (w₁.right.symm k) : ℤ) *
      v (w₂.right.symm (w₁.right.symm k)))
  ring

/-- Bundled `MulAction WeylB5 Weight` realizing `weylB5ActWeight`. -/
def weylB5ActWeight_mulAction : MulAction WeylB5 Weight where
  smul := weylB5ActWeight
  one_smul := weylB5ActWeight_one
  mul_smul := weylB5ActWeight_mul

theorem weylB5ActWeight_perm (σ : Equiv.Perm (Fin 5)) (v : Weight) :
    weylB5ActWeight (SemidirectProduct.inr σ) v = permuteWeight σ v := by
  ext k
  simp [weylB5ActWeight, permuteWeight]

theorem weylB5ActWeight_sign (i : Fin 5) (v : Weight) :
    weylB5ActWeight (SemidirectProduct.inl (fun k => if k = i then (-1 : ℤˣ) else 1)) v =
      signWeight i v := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [weylB5ActWeight, signWeight, Equiv.Perm.one_def]
  · simp [weylB5ActWeight, signWeight, hk, Equiv.Perm.one_def]

private def unitsIntToZMod2 (u : ℤˣ) : ZMod 2 :=
  if (u : ℤ) = 1 then 0 else 1

private theorem unitsIntToZMod2_one : unitsIntToZMod2 1 = 0 := rfl

private theorem unitsIntToZMod2_mul (u v : ℤˣ) :
    unitsIntToZMod2 (u * v) = unitsIntToZMod2 u + unitsIntToZMod2 v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

private theorem unitsIntToZMod2_prod {ι : Type*} (s : Finset ι) (f : ι → ℤˣ) :
    unitsIntToZMod2 (∏ i ∈ s, f i) = ∑ i ∈ s, unitsIntToZMod2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitsIntToZMod2_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, unitsIntToZMod2_mul, ih]

private theorem unitsIntToZMod2_eq_zero_iff (u : ℤˣ) :
    unitsIntToZMod2 u = 0 ↔ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- Equivalence between `WeylD5Abs` and `AnyonFiniteSpinBraid.TypeDParameters 5`. -/
def weylD5AbsEquivTypeDParameters : WeylD5Abs ≃ TypeDParameters 5 where
  toFun w :=
    (⟨fun k => unitsIntToZMod2 (w.1.left k), by
      have hw : ∏ k : Fin 5, w.1.left k = 1 := MonoidHom.mem_ker.mp w.2
      rw [← unitsIntToZMod2_prod, hw, unitsIntToZMod2_one]⟩,
    w.1.right)
  invFun p :=
    ⟨SemidirectProduct.equivProd.symm
      (fun k => if p.1.1 k = 0 then (1 : ℤˣ) else -1, p.2), by
      rw [WeylD5Abs, MonoidHom.mem_ker]
      change (∏ k : Fin 5, if p.1.1 k = 0 then (1 : ℤˣ) else -1) = 1
      rw [← unitsIntToZMod2_eq_zero_iff, unitsIntToZMod2_prod]
      have hterm : ∀ k : Fin 5,
          unitsIntToZMod2 (if p.1.1 k = 0 then (1 : ℤˣ) else -1) = p.1.1 k := by
        intro k
        by_cases h0 : (p.1.1 k).val = 0
        · have hk0 : p.1.1 k = 0 := Fin.ext (by exact h0)
          simp [hk0, unitsIntToZMod2]
        · have hv := ZMod.val_lt (p.1.1 k)
          have hk1 : p.1.1 k = 1 := Fin.ext (by
            change (p.1.1 k).val = (1 : ZMod 2).val
            rw [ZMod.val_one]
            omega)
          simp [hk1, unitsIntToZMod2]
      simp_rw [hterm]
      exact p.1.2⟩
  left_inv w := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · ext k
      rcases Int.units_eq_one_or (w.1.left k) with hk | hk <;>
        simp [hk, unitsIntToZMod2]
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      ext k
      by_cases h0 : (p.1.1 k).val = 0
      · have hk0 : p.1.1 k = 0 := Fin.ext (by exact h0)
        simp [hk0, unitsIntToZMod2]
      · have hv := ZMod.val_lt (p.1.1 k)
        have hk1 : p.1.1 k = 1 := Fin.ext (by
          change (p.1.1 k).val = (1 : ZMod 2).val
          rw [ZMod.val_one]
          omega)
        simp [hk1, unitsIntToZMod2]
    · rfl

theorem W_D5_card_eq_typeDParameters_card :
    Fintype.card W_D5 = Fintype.card (TypeDParameters 5) := by
  rw [W_D5_card, TypeDParameterCounting.rank_five_parameter_card]

theorem W_D5_card_eq_gapD5Order :
    Fintype.card W_D5 = gapD5Order := by
  rw [W_D5_card, CoxeterDQuotientCertificate.D5_order_readout]

private theorem permMat5_mul_single_mul_transpose (σ : Equiv.Perm (Fin 5)) (k : Fin 5) :
    permMat5 σ * Matrix.single k k (1 : ℝ) * (permMat5 σ)ᵀ = Matrix.single (σ k) (σ k) (1 : ℝ) := by
  ext i j
  rw [permMat5_transpose, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  have hL : ∀ x : Fin 5,
      (∑ y : Fin 5, permMat5 σ i y * Matrix.single k k (1 : ℝ) y x) *
        permMat5 σ⁻¹ x j =
      if x = k then (if i = σ k then (if x = σ⁻¹ j then 1 else 0) else 0) else 0 := by
    intro x
    by_cases hxk : x = k
    · subst hxk
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy, Ne.symm hy]) (by simp)]
      simp only [permMat5, Matrix.single_apply, ↓reduceIte, mul_one]
      by_cases hi : i = σ x <;> by_cases hj : x = σ⁻¹ j <;> simp [hi, hj]
    · have h0 : ∀ y : Fin 5, permMat5 σ i y * Matrix.single k k (1 : ℝ) y x = 0 := by
        intro y
        simp [Matrix.single_apply, Ne.symm hxk]
      simp [h0, hxk]
  simp_rw [hL]
  rw [Finset.sum_eq_single k (fun x _ hx => by simp [hx]) (by simp)]
  simp only [↓reduceIte]
  have hkj : k = (σ⁻¹ : Equiv.Perm (Fin 5)) j ↔ σ k = j := by
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, eq_comm]
  simp only [Matrix.single_apply]
  by_cases hi : i = σ k <;> by_cases hj : σ k = j
  · simp [hi, hj, hkj.mpr hj]
  · have hk' : k ≠ (Equiv.symm σ) j := by
      simpa [Equiv.Perm.coe_inv] using mt hkj.mp hj
    simp [hi, hj, hk']
  · simp [hi, Ne.symm hi]
  · simp [hi, Ne.symm hi]

theorem weylB5SplitMat_conj_H10 (w : WeylB5) (k : Fin 5) :
    weylB5SplitMat w * H10 k * (weylB5SplitMat w)ᵀ =
      ((w.left (w.right k) : ℤ) : ℝ) • H10 (w.right k) := by
  let s : ℝ := ((Equiv.Perm.sign w.right : ℤ) : ℝ)
  have hs2 : s * s = 1 := by
    dsimp [s]
    rcases Int.units_eq_one_or (Equiv.Perm.sign w.right) with h | h <;> simp [h]
  have h12 : (s • permMat5 w.right) * Matrix.single k k (1 : ℝ) *
      (s • (signDiag5 w.left * permMat5 w.right))ᵀ =
      ((w.left (w.right k) : ℤ) : ℝ) • Matrix.single (w.right k) (w.right k) (1 : ℝ) := by
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, signDiag5_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, one_smul]
    calc
      permMat5 w.right * Matrix.single k k (1 : ℝ) * ((permMat5 w.right)ᵀ * signDiag5 w.left)
          = (permMat5 w.right * Matrix.single k k (1 : ℝ) * (permMat5 w.right)ᵀ) *
              signDiag5 w.left := by noncomm_ring
      _ = Matrix.single (w.right k) (w.right k) (1 : ℝ) * signDiag5 w.left := by
            rw [permMat5_mul_single_mul_transpose]
      _ = ((w.left (w.right k) : ℤ) : ℝ) • Matrix.single (w.right k) (w.right k) (1 : ℝ) := by
            ext i j
            simp only [signDiag5, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply,
              Matrix.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
            by_cases h1 : i = w.right k <;> by_cases h2 : w.right k = j
            · subst h1; subst h2; simp
            · simp [h1, h2]
            · simp [h1, h2, Ne.symm h1]
            · simp [h1, h2]
  have h21 : (s • (signDiag5 w.left * permMat5 w.right)) * Matrix.single k k (1 : ℝ) *
      (s • permMat5 w.right)ᵀ =
      ((w.left (w.right k) : ℤ) : ℝ) • Matrix.single (w.right k) (w.right k) (1 : ℝ) := by
    have hsT : (Matrix.single k k (1 : ℝ))ᵀ = Matrix.single k k (1 : ℝ) := by
      ext a b; simp [Matrix.single_apply, Matrix.transpose_apply, and_comm]
    have hsT2 : (Matrix.single (w.right k) (w.right k) (1 : ℝ))ᵀ =
        Matrix.single (w.right k) (w.right k) (1 : ℝ) := by
      ext a b; simp [Matrix.single_apply, Matrix.transpose_apply, and_comm]
    have hT := congrArg Matrix.transpose h12
    simpa [Matrix.transpose_mul, Matrix.transpose_smul, hsT, hsT2,
      Matrix.transpose_transpose, mul_assoc] using hT
  rw [weylB5SplitMat, H10, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  change Matrix.fromBlocks 0
      ((s • permMat5 w.right) * Matrix.single k k (1 : ℝ) *
        (s • (signDiag5 w.left * permMat5 w.right))ᵀ)
      ((s • (signDiag5 w.left * permMat5 w.right)) * Matrix.single k k (1 : ℝ) *
        (s • permMat5 w.right)ᵀ) 0 = _
  rw [h12, h21]
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    simp [H10, Matrix.single_apply, mul_ite, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

theorem weylB5SplitMat_conj_cartanH (w : WeylB5) (h : Fin 5 → ℝ) :
    weylB5SplitMat w * cartanH h * (weylB5SplitMat w)ᵀ =
      cartanH (fun j => ((w.left j : ℤ) : ℝ) * h (w.right.symm j)) := by
  rw [cartanH, Finset.mul_sum, Finset.sum_mul]
  have hsum : ∑ k : Fin 5, weylB5SplitMat w * (h k • H10 k) * (weylB5SplitMat w)ᵀ =
      ∑ k : Fin 5, (((w.left (w.right k) : ℤ) : ℝ) * h (w.right.symm (w.right k))) •
        H10 (w.right k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, weylB5SplitMat_conj_H10, smul_smul,
      Equiv.symm_apply_apply, mul_comm]
  rw [hsum, cartanH]
  exact Equiv.sum_comp w.right
    (fun j => (((w.left j : ℤ) : ℝ) * h (w.right.symm j)) • H10 j)

theorem weylB5SplitMat_conj_hyperbolicBlocks (w : WeylB5) (a b : Fin 5 → ℝ) :
    weylB5SplitMat w *
        Matrix.fromBlocks (Matrix.diagonal a) (Matrix.diagonal b)
          (Matrix.diagonal b) (Matrix.diagonal a) *
        (weylB5SplitMat w)ᵀ =
      Matrix.fromBlocks
        (Matrix.diagonal (fun j => a (w.right.symm j)))
        (Matrix.diagonal (fun j => ((w.left j : ℤ) : ℝ) * b (w.right.symm j)))
        (Matrix.diagonal (fun j => ((w.left j : ℤ) : ℝ) * b (w.right.symm j)))
        (Matrix.diagonal (fun j => a (w.right.symm j))) := by
  let s : ℝ := ((Equiv.Perm.sign w.right : ℤ) : ℝ)
  have hs2 : s * s = 1 := by
    dsimp [s]
    rcases Int.units_eq_one_or (Equiv.Perm.sign w.right) with h | h <;> simp [h]
  have hPdiagP : ∀ d : Fin 5 → ℝ,
      permMat5 w.right * Matrix.diagonal d * (permMat5 w.right)ᵀ =
        Matrix.diagonal (fun j => d (w.right.symm j)) := by
    intro d
    ext i j
    rw [permMat5_transpose, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    have hL : ∀ x : Fin 5,
        (∑ y : Fin 5, permMat5 w.right i y * Matrix.diagonal d y x) *
          permMat5 w.right⁻¹ x j =
        if x = w.right.symm i then (if i = w.right (w.right.symm i) then
          (if x = w.right⁻¹ j then d x else 0) else 0) else 0 := by
      intro x
      by_cases hx : x = w.right.symm i
      · subst hx
        rw [Finset.sum_eq_single (w.right.symm i)
          (fun y _ hy => by simp [Matrix.diagonal_apply, hy]) (by simp)]
        simp [permMat5, Matrix.diagonal_apply]
      · have h0 : ∀ y : Fin 5, permMat5 w.right i y * Matrix.diagonal d y x = 0 := by
          intro y
          by_cases hyx : y = x
          · subst hyx
            have hne : i ≠ w.right y := fun heq => hx (by simp [heq])
            simp [permMat5, hne]
          · simp [Matrix.diagonal_apply, hyx]
        simp [h0, hx]
    simp_rw [hL]
    rw [Finset.sum_eq_single (w.right.symm i) (fun x _ hx => by simp [hx]) (by simp)]
    simp only [Equiv.apply_symm_apply, ↓reduceIte, Matrix.diagonal_apply]
    have hij : w.right.symm i = w.right⁻¹ j ↔ i = j := by
      rw [show w.right.symm = w.right⁻¹ from rfl]
      exact (w.right⁻¹).injective.eq_iff
    by_cases h : i = j
    · subst h; simp
    · have hij' : w.right.symm i ≠ w.right⁻¹ j := fun heq => h (hij.mp heq)
      simp [h, hij']
  have h11 : (s • permMat5 w.right) * Matrix.diagonal a * (s • permMat5 w.right)ᵀ =
      Matrix.diagonal (fun j => a (w.right.symm j)) := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, one_smul]
    exact hPdiagP a
  have h22 : (s • (signDiag5 w.left * permMat5 w.right)) * Matrix.diagonal a *
      (s • (signDiag5 w.left * permMat5 w.right))ᵀ =
      Matrix.diagonal (fun j => a (w.right.symm j)) := by
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, signDiag5_transpose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hs2, one_smul]
    calc
      (signDiag5 w.left * permMat5 w.right) * Matrix.diagonal a *
          ((permMat5 w.right)ᵀ * signDiag5 w.left)
          = signDiag5 w.left * (permMat5 w.right * Matrix.diagonal a * (permMat5 w.right)ᵀ) *
              signDiag5 w.left := by noncomm_ring
      _ = signDiag5 w.left * Matrix.diagonal (fun j => a (w.right.symm j)) * signDiag5 w.left := by
            rw [hPdiagP a]
      _ = Matrix.diagonal (fun j => a (w.right.symm j)) := by
            ext i j
            simp only [signDiag5, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
            split_ifs with hij
            · subst hij
              rcases Int.units_eq_one_or (w.left i) with hi | hi <;> simp [hi]
            · rfl
  have h12 : (s • permMat5 w.right) * Matrix.diagonal b *
      (s • (signDiag5 w.left * permMat5 w.right))ᵀ =
      Matrix.diagonal (fun j => ((w.left j : ℤ) : ℝ) * b (w.right.symm j)) := by
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, signDiag5_transpose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hs2, one_smul]
    calc
      permMat5 w.right * Matrix.diagonal b * ((permMat5 w.right)ᵀ * signDiag5 w.left)
          = (permMat5 w.right * Matrix.diagonal b * (permMat5 w.right)ᵀ) *
              signDiag5 w.left := by noncomm_ring
      _ = Matrix.diagonal (fun j => b (w.right.symm j)) * signDiag5 w.left := by
            rw [hPdiagP b]
      _ = Matrix.diagonal (fun j => ((w.left j : ℤ) : ℝ) * b (w.right.symm j)) := by
            ext i j
            simp only [signDiag5, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
            split_ifs <;> simp_all [mul_comm]
  have h21 : (s • (signDiag5 w.left * permMat5 w.right)) * Matrix.diagonal b *
      (s • permMat5 w.right)ᵀ =
      Matrix.diagonal (fun j => ((w.left j : ℤ) : ℝ) * b (w.right.symm j)) := by
    have hT := congrArg Matrix.transpose h12
    simpa [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.diagonal_transpose,
      Matrix.transpose_transpose, mul_assoc] using hT
  rw [weylB5SplitMat, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  change Matrix.fromBlocks
      ((s • permMat5 w.right) * Matrix.diagonal a * (s • permMat5 w.right)ᵀ)
      ((s • permMat5 w.right) * Matrix.diagonal b * (s • (signDiag5 w.left * permMat5 w.right))ᵀ)
      ((s • (signDiag5 w.left * permMat5 w.right)) * Matrix.diagonal b * (s • permMat5 w.right)ᵀ)
      ((s • (signDiag5 w.left * permMat5 w.right)) * Matrix.diagonal a *
        (s • (signDiag5 w.left * permMat5 w.right))ᵀ) = _
  rw [h11, h12, h21, h22]

theorem weylB5SplitMat_mulVec_wPlus (w : WeylB5) (k : Fin 5) :
    weylB5SplitMat w *ᵥ wPlus k =
      ((Equiv.Perm.sign w.right : ℤ) : ℝ) •
        (if w.left (w.right k) = 1 then wPlus (w.right k) else wMinus (w.right k)) := by
  have hperm : permMat5 w.right *ᵥ Pi.single k (1 : ℝ) = Pi.single (w.right k) (1 : ℝ) := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp [permMat5, Pi.single_apply]
  have hdiag : signDiag5 w.left *ᵥ Pi.single (w.right k) (1 : ℝ) =
      ((w.left (w.right k) : ℤ) : ℝ) • Pi.single (w.right k) (1 : ℝ) := by
    ext i
    rw [signDiag5, Matrix.mulVec_diagonal]
    by_cases hi : i = w.right k
    · subst hi; simp
    · simp [hi]
  rw [weylB5SplitMat, wPlus, eVec, fVec]
  ext p
  rcases p with i | i
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Pi.add_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have hsum : (∑ x : Fin 5, permMat5 w.right i x * (Pi.single k (1 : ℝ) : Fin 5 → ℝ) x) =
        (Pi.single (w.right k) (1 : ℝ) : Fin 5 → ℝ) i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hperm i
    rw [hsum]
    rcases Int.units_eq_one_or (w.left (w.right k)) with h | h <;>
      · simp [h, wPlus, wMinus, eVec, fVec, Pi.single_apply]; try (split_ifs <;> ring)
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Pi.add_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have hsum : (∑ x : Fin 5, (signDiag5 w.left * permMat5 w.right) i x *
          (Pi.single k (1 : ℝ) : Fin 5 → ℝ) x) =
        ((w.left (w.right k) : ℤ) : ℝ) * (Pi.single (w.right k) (1 : ℝ) : Fin 5 → ℝ) i := by
      have hm : (signDiag5 w.left * permMat5 w.right) *ᵥ Pi.single k (1 : ℝ) =
          ((w.left (w.right k) : ℤ) : ℝ) • Pi.single (w.right k) (1 : ℝ) := by
        rw [← Matrix.mulVec_mulVec, hperm, hdiag]
      simpa [Matrix.mulVec, dotProduct] using congrFun hm i
    rw [hsum]
    rcases Int.units_eq_one_or (w.left (w.right k)) with h | h <;>
      · simp [h, wPlus, wMinus, eVec, fVec, Pi.single_apply]; try (split_ifs <;> ring)

theorem weylB5SplitMat_mulVec_wMinus (w : WeylB5) (k : Fin 5) :
    weylB5SplitMat w *ᵥ wMinus k =
      ((Equiv.Perm.sign w.right : ℤ) : ℝ) •
        (if w.left (w.right k) = 1 then wMinus (w.right k) else wPlus (w.right k)) := by
  have hperm : permMat5 w.right *ᵥ Pi.single k (1 : ℝ) = Pi.single (w.right k) (1 : ℝ) := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp [permMat5, Pi.single_apply]
  have hdiag : signDiag5 w.left *ᵥ Pi.single (w.right k) (1 : ℝ) =
      ((w.left (w.right k) : ℤ) : ℝ) • Pi.single (w.right k) (1 : ℝ) := by
    ext i
    rw [signDiag5, Matrix.mulVec_diagonal]
    by_cases hi : i = w.right k
    · subst hi; simp
    · simp [hi]
  rw [weylB5SplitMat, wMinus, eVec, fVec]
  ext p
  rcases p with i | i
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Pi.sub_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero, Matrix.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have hsum : (∑ x : Fin 5, permMat5 w.right i x * (Pi.single k (1 : ℝ) : Fin 5 → ℝ) x) =
        (Pi.single (w.right k) (1 : ℝ) : Fin 5 → ℝ) i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hperm i
    rw [hsum]
    rcases Int.units_eq_one_or (w.left (w.right k)) with h | h <;>
      · simp [h, wPlus, wMinus, eVec, fVec, Pi.single_apply]; try (split_ifs <;> ring)
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Pi.sub_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, zero_sub, mul_neg,
      Finset.sum_neg_distrib, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have hsum : (∑ x : Fin 5, (signDiag5 w.left * permMat5 w.right) i x *
          (Pi.single k (1 : ℝ) : Fin 5 → ℝ) x) =
        ((w.left (w.right k) : ℤ) : ℝ) * (Pi.single (w.right k) (1 : ℝ) : Fin 5 → ℝ) i := by
      have hm : (signDiag5 w.left * permMat5 w.right) *ᵥ Pi.single k (1 : ℝ) =
          ((w.left (w.right k) : ℤ) : ℝ) • Pi.single (w.right k) (1 : ℝ) := by
        rw [← Matrix.mulVec_mulVec, hperm, hdiag]
      simpa [Matrix.mulVec, dotProduct] using congrFun hm i
    rw [hsum]
    rcases Int.units_eq_one_or (w.left (w.right k)) with h | h <;>
      · simp [h, wPlus, wMinus, eVec, fVec, Pi.single_apply]; try (split_ifs <;> ring)

end InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
end noncomputable section
