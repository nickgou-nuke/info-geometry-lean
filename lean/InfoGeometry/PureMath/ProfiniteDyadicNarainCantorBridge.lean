/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
import InfoGeometry.PureMath.CantorBitwordLattice
import InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Profinite, Dyadic-Colimit, and Cantor Inverse-Limit Bridges for `O(d, d; ℤ)`

Pure-mathematics formalization connecting the three-level commuting triangle
(`OrthogonalGrassmannianNarainCRT`) with categorical inverse limits, dyadic
localization colimits, and the Cantor boundary limit cone (`UHFInductiveColimitBoundaryInverseLimit`):

1. **Bridge A (Profinite Split Orthogonal Inverse Limit):** Contravariant transition
   homomorphisms `m ∣ n ↦ (O(d, d; ZMod n) →* O(d, d; ZMod m))`, their functoriality
   and cone compatibility, the projective limit group `ProfiniteSplitOrthogonal d`,
   the injective group homomorphism `SplitOrthogonalZ d →* ProfiniteSplitOrthogonal d`,
   and equivariant transition projections on `IsotropicInvolutionZMod`.
2. **Bridge B (Dyadic Colimit Factorization & Nested Dyadic Interval Limit):**
   Factorization `O(d, d; ℤ) ↪ O(d, d; ℤ[2^{-B}]) → O(d, d; ℝ)` through
   `Localization.Away ((2 ^ B : ℕ) : ℤ)`, plus the dual nested dyadic interval
   inverse-limit tower `NestedDyadicTower` yielding a unique real limit point
   `x ∈ ⋂_k [a_k / 2^k, (a_k + 1) / 2^k]` and the canonical tower attached to any `x : ℝ`.
3. **Bridge C (Morton Bit-Interleaving Homeomorphism of Prefix-Limit Cones):**
   Homeomorphism `cantorDeinterleaveHomeo d hd : CantorBoundary ≃ₜ (Fin d → CantorBoundary)`
   transported across `prefixBoundaryLimitIso` to a homeomorphism of categorical inverse
   limits `(limit prefixDiagram) ≃ₜ (Fin d → limit prefixDiagram)` preserving finite-prefix
   coordinates, plus compatibility of the base-`2` odometer `x ↦ x + 1` along `ZMod (2^b) → ZMod (2^a)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge

open scoped BigOperators
open Matrix
open CategoryTheory CategoryTheory.Limits
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.PureMath.OzakiNarainLeechCRT
open InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
open InfoGeometry.PureMath.CantorBitwordLattice
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit

section BridgeAProfiniteSplitOrthogonal

/-- Transition projections preserve the standard hyperbolic Gram matrix. -/
lemma proj_standard_hyperbolic_gram_zmod {d m n : ℕ} (h : m ∣ n) :
    (standardHyperbolicGramZMod d n).map (ZMod.castHom h (ZMod m)) =
      standardHyperbolicGramZMod d m := by
  ext i j
  change (ZMod.castHom h (ZMod m)) ((standardHyperbolicGram d i j : ℤ) : ZMod n) =
    ((standardHyperbolicGram d i j : ℤ) : ZMod m)
  exact map_intCast (ZMod.castHom h (ZMod m)) _

/-- Transition homomorphism `O(d, d; ZMod n) →* O(d, d; ZMod m)` induced by `m ∣ n`. -/
def projSplitOrthogonalZMod {d m n : ℕ} (h : m ∣ n) :
    SplitOrthogonalZMod d n →* SplitOrthogonalZMod d m where
  toFun g :=
    ⟨g.1.map (ZMod.castHom h (ZMod m)), by
      let φ := ZMod.castHom h (ZMod m)
      have htr : (g.1.map φ)ᵀ = g.1ᵀ.map φ := by
        ext i j; rfl
      rw [htr, ← proj_standard_hyperbolic_gram_zmod h, ← Matrix.map_mul, ← Matrix.map_mul, g.2]⟩
  map_one' := by
    apply SplitOrthogonalZMod.ext
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [SplitOrthogonalZMod.one_val, Matrix.map_apply, Matrix.one_apply_eq]
      exact map_one (ZMod.castHom h (ZMod m))
    · simp only [SplitOrthogonalZMod.one_val, Matrix.map_apply, Matrix.one_apply_ne hij]
      exact map_zero (ZMod.castHom h (ZMod m))
  map_mul' g₁ g₂ := by
    apply SplitOrthogonalZMod.ext
    exact Matrix.map_mul

/-- Identity functoriality of `projSplitOrthogonalZMod`. -/
theorem proj_split_orthogonal_zmod_refl (d m : ℕ) (g : SplitOrthogonalZMod d m) :
    projSplitOrthogonalZMod (dvd_refl m) g = g := by
  apply SplitOrthogonalZMod.ext
  ext i j
  change (ZMod.castHom (dvd_refl m) (ZMod m)) (g.1 i j) = g.1 i j
  simp [ZMod.castHom_self]

/-- Composition functoriality of `projSplitOrthogonalZMod`. -/
theorem proj_split_orthogonal_zmod_comp {d k m n : ℕ} (h₁ : k ∣ m) (h₂ : m ∣ n)
    (g : SplitOrthogonalZMod d n) :
    projSplitOrthogonalZMod h₁ (projSplitOrthogonalZMod h₂ g) =
      projSplitOrthogonalZMod (dvd_trans h₁ h₂) g := by
  apply SplitOrthogonalZMod.ext
  ext i j
  change (ZMod.castHom h₁ (ZMod k)) ((ZMod.castHom h₂ (ZMod m)) (g.1 i j)) =
    (ZMod.castHom (dvd_trans h₁ h₂) (ZMod k)) (g.1 i j)
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

/-- Cone compatibility of modular reductions `O(d, d; ℤ) →* O(d, d; ZMod n) →* O(d, d; ZMod m)`. -/
theorem proj_comp_reduce_split_orthogonal_zmod {d m n : ℕ} (h : m ∣ n)
    (g : SplitOrthogonalZ d) :
    projSplitOrthogonalZMod h (reduceSplitOrthogonalZMod d n g) =
      reduceSplitOrthogonalZMod d m g := by
  apply SplitOrthogonalZMod.ext
  ext i j
  change (ZMod.castHom h (ZMod m)) ((g.1 i j : ℤ) : ZMod n) = ((g.1 i j : ℤ) : ZMod m)
  exact map_intCast (ZMod.castHom h (ZMod m)) _

/-- Explicit projective limit group `varprojlim_{m > 0} O(d, d; ZMod m)`. -/
structure ProfiniteSplitOrthogonal (d : ℕ) where
  comp : ∀ m : ℕ, 0 < m → SplitOrthogonalZMod d m
  compat : ∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n),
    projSplitOrthogonalZMod h (comp n hn) = comp m hm

@[ext]
theorem profinite_split_orthogonal_ext {d : ℕ} {x y : ProfiniteSplitOrthogonal d}
    (h : ∀ m (hm : 0 < m), x.comp m hm = y.comp m hm) : x = y := by
  cases x with
  | mk cx hcx =>
    cases y with
    | mk cy hcy =>
      have hfun : cx = cy := funext fun m => funext fun hm => h m hm
      subst hfun
      rfl

/-- Canonical identity element of `ProfiniteSplitOrthogonal d`. -/
def profiniteSplitOrthogonalOne (d : ℕ) : ProfiniteSplitOrthogonal d where
  comp _ _ := 1
  compat _ _ h := map_one (projSplitOrthogonalZMod h)

instance (d : ℕ) : Inhabited (ProfiniteSplitOrthogonal d) :=
  ⟨profiniteSplitOrthogonalOne d⟩

instance (d : ℕ) : Group (ProfiniteSplitOrthogonal d) where
  one := profiniteSplitOrthogonalOne d
  mul x y :=
    { comp := fun m hm => x.comp m hm * y.comp m hm
      compat := fun hm hn h => by
        rw [map_mul, x.compat hm hn h, y.compat hm hn h] }
  inv x :=
    { comp := fun m hm => (x.comp m hm)⁻¹
      compat := fun hm hn h => by
        rw [map_inv, x.compat hm hn h] }
  mul_assoc x y z := by
    apply profinite_split_orthogonal_ext
    intro m hm
    exact mul_assoc (x.comp m hm) (y.comp m hm) (z.comp m hm)
  one_mul x := by
    apply profinite_split_orthogonal_ext
    intro m hm
    exact one_mul (x.comp m hm)
  mul_one x := by
    apply profinite_split_orthogonal_ext
    intro m hm
    exact mul_one (x.comp m hm)
  inv_mul_cancel x := by
    apply profinite_split_orthogonal_ext
    intro m hm
    exact inv_mul_cancel (x.comp m hm)

/-- Canonical cone homomorphism `O(d, d; ℤ) →* ProfiniteSplitOrthogonal d`. -/
def toProfiniteSplitOrthogonal (d : ℕ) : SplitOrthogonalZ d →* ProfiniteSplitOrthogonal d where
  toFun g :=
    { comp := fun m _ => reduceSplitOrthogonalZMod d m g
      compat := fun _ _ h => proj_comp_reduce_split_orthogonal_zmod h g }
  map_one' := by
    apply profinite_split_orthogonal_ext
    intro m _
    exact map_one (reduceSplitOrthogonalZMod d m)
  map_mul' g₁ g₂ := by
    apply profinite_split_orthogonal_ext
    intro m _
    exact map_mul (reduceSplitOrthogonalZMod d m) g₁ g₂

/-- Injectivity of the profinite completion cone map `O(d, d; ℤ) ↪ varprojlim_{m > 0} O(d, d; ZMod m)`. -/
theorem to_profinite_split_orthogonal_injective (d : ℕ) :
    Function.Injective (toProfiniteSplitOrthogonal d) := by
  intro g₁ g₂ h
  apply SplitOrthogonalZ.ext
  ext r c
  let M : ℕ := 2 * (Int.natAbs (g₁.1 r c) + Int.natAbs (g₂.1 r c) + 1) + 1
  have hMpos : 0 < M := by omega
  have hM_eq : reduceSplitOrthogonalZMod d M g₁ = reduceSplitOrthogonalZMod d M g₂ := by
    have := congrArg (fun x : ProfiniteSplitOrthogonal d => x.comp M hMpos) h
    exact this
  have hentry : (g₁.1 r c : ZMod M) = (g₂.1 r c : ZMod M) := by
    have hrc := congrArg (fun x : SplitOrthogonalZMod d M => x.1 r c) hM_eq
    change ((g₁.1 r c : ℤ) : ZMod M) = ((g₂.1 r c : ℤ) : ZMod M) at hrc
    exact hrc
  have hdvd : (M : ℤ) ∣ (g₁.1 r c - g₂.1 r c) := by
    have hzero : ((g₁.1 r c - g₂.1 r c : ℤ) : ZMod M) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hentry
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g₁.1 r c - g₂.1 r c) M).mp hzero
  have hlt : |g₁.1 r c - g₂.1 r c| < (M : ℤ) := by
    have h1 : |g₁.1 r c| = (Int.natAbs (g₁.1 r c) : ℤ) := Int.abs_eq_natAbs _
    have h2 : |g₂.1 r c| = (Int.natAbs (g₂.1 r c) : ℤ) := Int.abs_eq_natAbs _
    have htri : |g₁.1 r c - g₂.1 r c| ≤ |g₁.1 r c| + |g₂.1 r c| := abs_sub _ _
    have hMcast : (M : ℤ) = 2 * ((Int.natAbs (g₁.1 r c) : ℤ) + (Int.natAbs (g₂.1 r c) : ℤ) + 1) + 1 := by
      dsimp only [M]
      push_cast
      rfl
    linarith [htri, h1, h2, hMcast]
  rcases hdvd with ⟨k, hk⟩
  have hMposZ : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hMpos
  have hk_abs : |k| * (M : ℤ) < (M : ℤ) := by
    have habs : |g₁.1 r c - g₂.1 r c| = (M : ℤ) * |k| := by
      rw [hk, abs_mul, abs_of_pos hMposZ]
    linarith [hlt, habs]
  have hk0 : k = 0 := by
    by_contra hne
    have hge : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
    nlinarith [hk_abs, hMposZ, hge]
  rw [hk0, mul_zero] at hk
  linarith [hk]

/-- Transition projection on modular isotropic involutions induced by `m ∣ n`. -/
def projIsotropicInvolutionZMod {d m n : ℕ} (h : m ∣ n)
    (K : IsotropicInvolutionZMod d n) : IsotropicInvolutionZMod d m where
  mat := K.mat.map (ZMod.castHom h (ZMod m))
  sq_eq_one := by
    rw [← Matrix.map_mul, K.sq_eq_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.one_apply_eq]
      exact map_one (ZMod.castHom h (ZMod m))
    · simp only [Matrix.map_apply, Matrix.one_apply_ne hij]
      exact map_zero (ZMod.castHom h (ZMod m))
  skew_gram := by
    let φ := ZMod.castHom h (ZMod m)
    have htr : (K.mat.map φ)ᵀ = K.matᵀ.map φ := by
      ext i j; rfl
    rw [htr, ← proj_standard_hyperbolic_gram_zmod h, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (map_add _), K.skew_gram]
    ext i j
    simp

/-- Transition projections intertwine the modular conjugation action on isotropic involutions. -/
theorem proj_involution_action_comm {d m n : ℕ} (h : m ∣ n)
    (g : SplitOrthogonalZMod d n) (K : IsotropicInvolutionZMod d n) :
    projIsotropicInvolutionZMod h (actIsotropicInvolutionZMod g K) =
      actIsotropicInvolutionZMod (projSplitOrthogonalZMod h g)
        (projIsotropicInvolutionZMod h K) := by
  apply isotropic_involution_zmod_ext
  have hinv : (projSplitOrthogonalZMod h g)⁻¹.1 = (g⁻¹).1.map (ZMod.castHom h (ZMod m)) := by
    change ((projSplitOrthogonalZMod h g)⁻¹).1 = (projSplitOrthogonalZMod h g⁻¹).1
    rw [map_inv]
  change (g.1 * K.mat * (g⁻¹).1).map (ZMod.castHom h (ZMod m)) =
    g.1.map (ZMod.castHom h (ZMod m)) * K.mat.map (ZMod.castHom h (ZMod m)) *
      (projSplitOrthogonalZMod h g)⁻¹.1
  rw [hinv, Matrix.map_mul, Matrix.map_mul]

end BridgeAProfiniteSplitOrthogonal

section BridgeBDyadicColimitAndNestedIntervals

/-- Radix-`2^B` localization ring `ℤ[2^{-B}]` (isomorphic to the filtered colimit `varinjlim_s 2^{-sB} ℤ`). -/
abbrev DyadicRing (B : ℕ) : Type := Localization.Away ((2 ^ B : ℕ) : ℤ)

/-- Standard hyperbolic Gram matrix over `DyadicRing B`. -/
def standardHyperbolicGramDyadic (d B : ℕ) :
    Matrix (Fin (d * 2)) (Fin (d * 2)) (DyadicRing B) :=
  (standardHyperbolicGram d).map (Int.castRingHom (DyadicRing B))

/-- Symmetry of `standardHyperbolicGramDyadic d B`. -/
theorem standard_hyperbolic_gram_dyadic_symm (d B : ℕ) :
    (standardHyperbolicGramDyadic d B)ᵀ = standardHyperbolicGramDyadic d B := by
  unfold standardHyperbolicGramDyadic
  have htr : ((standardHyperbolicGram d).map (Int.castRingHom (DyadicRing B)))ᵀ =
      (standardHyperbolicGram d)ᵀ.map (Int.castRingHom (DyadicRing B)) := by
    ext i j; rfl
  rw [htr, standard_hyperbolic_gram_symm d]

/-- Involutivity `J² = 1` of `standardHyperbolicGramDyadic d B`. -/
theorem standard_hyperbolic_gram_dyadic_sq (d B : ℕ) :
    standardHyperbolicGramDyadic d B * standardHyperbolicGramDyadic d B = 1 := by
  unfold standardHyperbolicGramDyadic
  rw [← Matrix.map_mul, standard_hyperbolic_gram_sq d]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Split orthogonal group `O(d, d; ℤ[2^{-B}])` over the dyadic localization ring. -/
def SplitOrthogonalDyadic (d B : ℕ) : Type :=
  {M : Matrix (Fin (d * 2)) (Fin (d * 2)) (DyadicRing B) //
    Mᵀ * standardHyperbolicGramDyadic d B * M = standardHyperbolicGramDyadic d B}

namespace SplitOrthogonalDyadic

@[ext]
theorem ext {d B : ℕ} {g₁ g₂ : SplitOrthogonalDyadic d B} (h : g₁.1 = g₂.1) : g₁ = g₂ :=
  Subtype.ext h

private lemma inv_left_mul {d B : ℕ} (M : SplitOrthogonalDyadic d B) :
    (standardHyperbolicGramDyadic d B * M.1ᵀ * standardHyperbolicGramDyadic d B) * M.1 = 1 := by
  calc
    (standardHyperbolicGramDyadic d B * M.1ᵀ * standardHyperbolicGramDyadic d B) * M.1
        = standardHyperbolicGramDyadic d B *
            (M.1ᵀ * standardHyperbolicGramDyadic d B * M.1) := by
          simp only [Matrix.mul_assoc]
    _ = standardHyperbolicGramDyadic d B * standardHyperbolicGramDyadic d B := by rw [M.2]
    _ = 1 := standard_hyperbolic_gram_dyadic_sq d B

private lemma mul_inv_right {d B : ℕ} (M : SplitOrthogonalDyadic d B) :
    M.1 * (standardHyperbolicGramDyadic d B * M.1ᵀ * standardHyperbolicGramDyadic d B) = 1 :=
  _root_.mul_eq_one_comm.mp (inv_left_mul M)

private lemma conjugate_gram_eq {d B : ℕ} (M : SplitOrthogonalDyadic d B) :
    M.1 * standardHyperbolicGramDyadic d B * M.1ᵀ = standardHyperbolicGramDyadic d B := by
  calc
    M.1 * standardHyperbolicGramDyadic d B * M.1ᵀ
        = (M.1 * standardHyperbolicGramDyadic d B * M.1ᵀ) *
            (standardHyperbolicGramDyadic d B * standardHyperbolicGramDyadic d B) := by
          rw [standard_hyperbolic_gram_dyadic_sq d B, Matrix.mul_one]
    _ = (M.1 * (standardHyperbolicGramDyadic d B * M.1ᵀ * standardHyperbolicGramDyadic d B)) *
          standardHyperbolicGramDyadic d B := by
          simp only [Matrix.mul_assoc]
    _ = 1 * standardHyperbolicGramDyadic d B := by rw [mul_inv_right M]
    _ = standardHyperbolicGramDyadic d B := Matrix.one_mul _

private lemma inv_mem {d B : ℕ} (M : SplitOrthogonalDyadic d B) :
    (standardHyperbolicGramDyadic d B * M.1ᵀ * standardHyperbolicGramDyadic d B)ᵀ *
        standardHyperbolicGramDyadic d B *
        (standardHyperbolicGramDyadic d B * M.1ᵀ * standardHyperbolicGramDyadic d B) =
      standardHyperbolicGramDyadic d B := by
  calc
    (standardHyperbolicGramDyadic d B * M.1ᵀ * standardHyperbolicGramDyadic d B)ᵀ *
        standardHyperbolicGramDyadic d B *
        (standardHyperbolicGramDyadic d B * M.1ᵀ * standardHyperbolicGramDyadic d B)
        = standardHyperbolicGramDyadic d B *
            (M.1 * (standardHyperbolicGramDyadic d B * standardHyperbolicGramDyadic d B) *
              standardHyperbolicGramDyadic d B * M.1ᵀ) * standardHyperbolicGramDyadic d B := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            standard_hyperbolic_gram_dyadic_symm d B]
          simp only [Matrix.mul_assoc]
    _ = standardHyperbolicGramDyadic d B *
          (M.1 * standardHyperbolicGramDyadic d B * M.1ᵀ) * standardHyperbolicGramDyadic d B := by
          rw [standard_hyperbolic_gram_dyadic_sq d B, Matrix.mul_one]
    _ = standardHyperbolicGramDyadic d B * standardHyperbolicGramDyadic d B *
          standardHyperbolicGramDyadic d B := by
          rw [conjugate_gram_eq M]
    _ = standardHyperbolicGramDyadic d B := by
          rw [standard_hyperbolic_gram_dyadic_sq d B, Matrix.one_mul]

instance (d B : ℕ) : Group (SplitOrthogonalDyadic d B) where
  one := ⟨1, by simp⟩
  mul M N := ⟨M.1 * N.1, by
    rw [Matrix.transpose_mul]
    calc
      N.1ᵀ * M.1ᵀ * standardHyperbolicGramDyadic d B * (M.1 * N.1)
          = N.1ᵀ * (M.1ᵀ * standardHyperbolicGramDyadic d B * M.1) * N.1 := by
            simp only [Matrix.mul_assoc]
      _ = N.1ᵀ * standardHyperbolicGramDyadic d B * N.1 := by rw [M.2]
      _ = standardHyperbolicGramDyadic d B := N.2⟩
  inv M := ⟨standardHyperbolicGramDyadic d B * M.1ᵀ * standardHyperbolicGramDyadic d B, inv_mem M⟩
  mul_assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (Matrix.one_mul _)
  mul_one _ := Subtype.ext (Matrix.mul_one _)
  inv_mul_cancel M := Subtype.ext (inv_left_mul M)

instance (d B : ℕ) : Inhabited (SplitOrthogonalDyadic d B) := ⟨1⟩

@[simp] theorem one_val (d B : ℕ) : (1 : SplitOrthogonalDyadic d B).1 = 1 := rfl
@[simp] theorem mul_val {d B : ℕ} (g₁ g₂ : SplitOrthogonalDyadic d B) :
    (g₁ * g₂).1 = g₁.1 * g₂.1 := rfl

end SplitOrthogonalDyadic

/-- Canonical ring homomorphism `ℤ[2^{-B}] →+* ℝ`. -/
def dyadicRingToReal (B : ℕ) : DyadicRing B →+* ℝ :=
  IsLocalization.Away.lift (g := Int.castRingHom ℝ) ((2 ^ B : ℕ) : ℤ)
    (isUnit_iff_ne_zero.mpr (by
      change (((2 ^ B : ℕ) : ℤ) : ℝ) ≠ 0
      positivity))

/-- Embedding `O(d, d; ℤ) →* O(d, d; ℤ[2^{-B}])`. -/
def embedZToDyadic (d B : ℕ) : SplitOrthogonalZ d →* SplitOrthogonalDyadic d B where
  toFun g := ⟨g.1.map (Int.castRingHom (DyadicRing B)), by
    unfold standardHyperbolicGramDyadic
    have htr : (g.1.map (Int.castRingHom (DyadicRing B)))ᵀ =
        g.1ᵀ.map (Int.castRingHom (DyadicRing B)) := by
      ext i j; rfl
    rw [htr, ← Matrix.map_mul, ← Matrix.map_mul, g.2]⟩
  map_one' := by
    apply SplitOrthogonalDyadic.ext
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_mul' g₁ g₂ := by
    apply SplitOrthogonalDyadic.ext
    exact Matrix.map_mul

/-- Embedding `O(d, d; ℤ[2^{-B}]) →* O(d, d; ℝ)`. -/
def embedDyadicToR (d B : ℕ) : SplitOrthogonalDyadic d B →* SplitOrthogonalR d where
  toFun g := ⟨g.1.map (dyadicRingToReal B), by
    have hgram : (standardHyperbolicGramDyadic d B).map (dyadicRingToReal B) =
        standardHyperbolicGramR d := by
      ext i j
      change (dyadicRingToReal B) ((standardHyperbolicGram d i j : ℤ) : DyadicRing B) =
        ((standardHyperbolicGram d i j : ℤ) : ℝ)
      exact map_intCast (dyadicRingToReal B) _
    have htr : (g.1.map (dyadicRingToReal B))ᵀ = g.1ᵀ.map (dyadicRingToReal B) := by
      ext i j; rfl
    rw [htr, ← hgram, ← Matrix.map_mul, ← Matrix.map_mul, g.2]⟩
  map_one' := by
    apply SplitOrthogonalR.ext
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_mul' g₁ g₂ := by
    apply SplitOrthogonalR.ext
    exact Matrix.map_mul

/-- Exact factorization `O(d, d; ℤ) → O(d, d; ℤ[2^{-B}]) → O(d, d; ℝ)` agrees with `embedSplitOrthogonalZ`. -/
theorem embed_split_orthogonal_factors_through_dyadic (d B : ℕ) (g : SplitOrthogonalZ d) :
    embedDyadicToR d B (embedZToDyadic d B g) = embedSplitOrthogonalZ d g := by
  apply SplitOrthogonalR.ext
  ext i j
  change (dyadicRingToReal B) ((g.1 i j : ℤ) : DyadicRing B) = ((g.1 i j : ℤ) : ℝ)
  exact map_intCast (dyadicRingToReal B) _

/-- Injectivity of `O(d, d; ℤ) ↪ O(d, d; ℤ[2^{-B}])`. -/
theorem embed_z_to_dyadic_injective (d B : ℕ) :
    Function.Injective (embedZToDyadic d B) := by
  intro g₁ g₂ h
  apply embed_split_orthogonal_z_injective d
  rw [← embed_split_orthogonal_factors_through_dyadic d B g₁,
    ← embed_split_orthogonal_factors_through_dyadic d B g₂, h]

/-- Coherent inverse-limit tower of nested closed dyadic intervals `[a_k / 2^k, (a_k + 1) / 2^k]`. -/
structure NestedDyadicTower where
  num : ℕ → ℤ
  compat : ∀ k : ℕ, num (k + 1) = 2 * num k ∨ num (k + 1) = 2 * num k + 1

/-- Canonical zero nested dyadic tower `[0, 1/2^k]`. -/
def zeroNestedDyadicTower : NestedDyadicTower where
  num _ := 0
  compat _ := Or.inl rfl

instance : Inhabited NestedDyadicTower := ⟨zeroNestedDyadicTower⟩

/-- Lower endpoint `a_k / 2^k` of the `k`-th dyadic interval. -/
def dyadicLower (t : NestedDyadicTower) (k : ℕ) : ℝ :=
  (t.num k : ℝ) / (2 : ℝ) ^ k

/-- Upper endpoint `(a_k + 1) / 2^k` of the `k`-th dyadic interval. -/
def dyadicUpper (t : NestedDyadicTower) (k : ℕ) : ℝ :=
  ((t.num k : ℝ) + 1) / (2 : ℝ) ^ k

private lemma dyadic_lower_step (t : NestedDyadicTower) (k : ℕ) :
    dyadicLower t k ≤ dyadicLower t (k + 1) := by
  unfold dyadicLower
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [pow_succ, div_le_div_iff₀ hpow (by positivity)]
  rcases t.compat k with h | h <;> rw [h] <;> push_cast <;> nlinarith [hpow]

private lemma dyadic_upper_step (t : NestedDyadicTower) (k : ℕ) :
    dyadicUpper t (k + 1) ≤ dyadicUpper t k := by
  unfold dyadicUpper
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [pow_succ, div_le_div_iff₀ (by positivity) hpow]
  rcases t.compat k with h | h <;> rw [h] <;> push_cast <;> nlinarith [hpow]

/-- Lower endpoints form a monotone sequence. -/
theorem dyadic_lower_mono (t : NestedDyadicTower) : Monotone (dyadicLower t) :=
  monotone_nat_of_le_succ (dyadic_lower_step t)

/-- Upper endpoints form an antitone sequence. -/
theorem dyadic_upper_antitone (t : NestedDyadicTower) : Antitone (dyadicUpper t) :=
  antitone_nat_of_succ_le (dyadic_upper_step t)

/-- Every lower endpoint lies at or below every upper endpoint. -/
theorem dyadic_lower_le_upper (t : NestedDyadicTower) (j k : ℕ) :
    dyadicLower t j ≤ dyadicUpper t k := by
  have hself : ∀ n : ℕ, dyadicLower t n ≤ dyadicUpper t n := fun n => by
    unfold dyadicLower dyadicUpper
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hpow.le
  calc
    dyadicLower t j ≤ dyadicLower t (max j k) := dyadic_lower_mono t (le_max_left j k)
    _ ≤ dyadicUpper t (max j k) := hself (max j k)
    _ ≤ dyadicUpper t k := dyadic_upper_antitone t (le_max_right j k)

/-- Every coherent nested dyadic interval tower has a unique real intersection point. -/
theorem nested_dyadic_tower_exists_unique_limit (t : NestedDyadicTower) :
    ∃! x : ℝ, ∀ k : ℕ, dyadicLower t k ≤ x ∧ x ≤ dyadicUpper t k := by
  have hbdd : BddAbove (Set.range (dyadicLower t)) := by
    refine ⟨dyadicUpper t 0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact dyadic_lower_le_upper t j 0
  let x : ℝ := ⨆ k : ℕ, dyadicLower t k
  have hx : ∀ k : ℕ, dyadicLower t k ≤ x ∧ x ≤ dyadicUpper t k := fun k =>
    ⟨le_ciSup hbdd k, ciSup_le fun j => dyadic_lower_le_upper t j k⟩
  refine ⟨x, hx, ?_⟩
  intro y hy
  by_contra hne
  have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  have hwidth : |y - x| ≤ (1 / 2 : ℝ) ^ k := by
    have hx_k := hx k
    have hy_k := hy k
    have hgap : dyadicUpper t k - dyadicLower t k = (1 / 2 : ℝ) ^ k := by
      unfold dyadicUpper dyadicLower
      rw [one_div, inv_pow]
      ring
    rw [abs_le]
    constructor <;> linarith [hx_k.1, hx_k.2, hy_k.1, hy_k.2, hgap]
  linarith [hk, hwidth]

/-- Canonical nested dyadic interval tower determined by `x : ℝ` via binary flooring. -/
def realToNestedDyadicTower (x : ℝ) : NestedDyadicTower where
  num k := ⌊x * (2 : ℝ) ^ k⌋
  compat k := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hlo : (⌊x * (2 : ℝ) ^ k⌋ : ℝ) ≤ x * (2 : ℝ) ^ k := Int.floor_le _
    have hhi : x * (2 : ℝ) ^ k < (⌊x * (2 : ℝ) ^ k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo' : (2 * ⌊x * (2 : ℝ) ^ k⌋ : ℝ) ≤ x * (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; linarith
    have hhi' : x * (2 : ℝ) ^ (k + 1) < ((2 * ⌊x * (2 : ℝ) ^ k⌋ + 2 : ℤ) : ℝ) := by
      rw [pow_succ]; push_cast; linarith
    have hge : 2 * ⌊x * (2 : ℝ) ^ k⌋ ≤ ⌊x * (2 : ℝ) ^ (k + 1)⌋ := by
      exact Int.le_floor.mpr (by push_cast; exact hlo')
    have hlt : ⌊x * (2 : ℝ) ^ (k + 1)⌋ < 2 * ⌊x * (2 : ℝ) ^ k⌋ + 2 := by
      exact Int.floor_lt.mpr hhi'
    omega

/-- Every real number lies inside every stage of `realToNestedDyadicTower x`. -/
theorem real_to_nested_dyadic_contains (x : ℝ) (k : ℕ) :
    dyadicLower (realToNestedDyadicTower x) k ≤ x ∧
      x ≤ dyadicUpper (realToNestedDyadicTower x) k := by
  unfold dyadicLower dyadicUpper realToNestedDyadicTower
  dsimp only
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  constructor
  · rw [div_le_iff₀ hpow]
    exact Int.floor_le _
  · rw [le_div_iff₀ hpow]
    exact (Int.lt_floor_add_one _).le

end BridgeBDyadicColimitAndNestedIntervals

section BridgeCMortonPrefixLimitCone

/-- Morton bit-deinterleaving lifted to a homeomorphism `CantorBoundary ≃ₜ (Fin d → CantorBoundary)`. -/
def cantorDeinterleaveHomeo (d : ℕ) (hd : 0 < d) :
    CantorBoundary ≃ₜ (Fin d → CantorBoundary) where
  toEquiv := cantorDeinterleave d hd
  continuous_toFun :=
    continuous_pi fun r => continuous_pi fun k => continuous_apply (d * k + r.val)
  continuous_invFun :=
    continuous_pi fun n =>
      (continuous_apply (n / d)).comp
        (continuous_apply (⟨n % d, Nat.mod_lt n hd⟩ : Fin d))

/-- Morton bit-deinterleaving lifted across `prefixBoundaryLimitIso` to a homeomorphism of
categorical inverse limits `(limit prefixDiagram) ≃ₜ (Fin d → limit prefixDiagram)`. -/
def prefixLimitDeinterleaveHomeo (d : ℕ) (hd : 0 < d) :
    (↑(limit prefixDiagram)) ≃ₜ (Fin d → ↑(limit prefixDiagram)) :=
  (TopCat.homeoOfIso prefixBoundaryLimitIso).symm.trans <|
    (cantorDeinterleaveHomeo d hd).trans <|
      Homeomorph.piCongrRight fun _ => TopCat.homeoOfIso prefixBoundaryLimitIso

/-- Compatibility of `prefixLimitDeinterleaveHomeo` with finite-prefix cone projections. -/
theorem prefix_limit_deinterleave_proj (d : ℕ) (hd : 0 < d)
    (x : ↑(limit prefixDiagram)) (r : Fin d) (k : ℕ) :
    (limit.π prefixDiagram (Opposite.op (k + 1))).hom
        (prefixLimitDeinterleaveHomeo d hd x r) (Fin.last k) =
      (limit.π prefixDiagram (Opposite.op (d * k + r.val + 1))).hom
        x (Fin.last (d * k + r.val)) := by
  let e := TopCat.homeoOfIso prefixBoundaryLimitIso
  let b : CantorBoundary := e.symm x
  have hxb : e b = x := e.apply_symm_apply x
  have hlhs :
      (limit.π prefixDiagram (Opposite.op (k + 1))).hom
          (prefixLimitDeinterleaveHomeo d hd x r) (Fin.last k) =
        b (d * k + r.val) := by
    have heq : prefixLimitDeinterleaveHomeo d hd x r =
        prefixBoundaryLimitIso.hom.hom (cantorDeinterleave d hd b r) := rfl
    rw [heq, prefixBoundaryLimitIso_hom_apply]
    rfl
  have hrhs :
      (limit.π prefixDiagram (Opposite.op (d * k + r.val + 1))).hom
          x (Fin.last (d * k + r.val)) =
        b (d * k + r.val) := by
    rw [← hxb]
    change (limit.π prefixDiagram (Opposite.op (d * k + r.val + 1))).hom
        (prefixBoundaryLimitIso.hom.hom b) (Fin.last (d * k + r.val)) =
      b (d * k + r.val)
    rw [prefixBoundaryLimitIso_hom_apply]
    rfl
  rw [hlhs, hrhs]

/-- Compatibility of the base-`2` odometer `x ↦ x + 1` along `ZMod (2^b) → ZMod (2^a)`. -/
theorem zmod_two_pow_odometer_compat {a b : ℕ} (hab : a ≤ b) (x : ZMod (2 ^ b)) :
    ZMod.castHom (pow_dvd_pow 2 hab) (ZMod (2 ^ a)) (x + 1) =
      ZMod.castHom (pow_dvd_pow 2 hab) (ZMod (2 ^ a)) x + 1 := by
  rw [map_add, map_one]

end BridgeCMortonPrefixLimitCone

section NoncommutativityWitnesses

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) (ZMod m)` when `1 < m`. -/
theorem mat2_zmod_noncomm_witness (m : ℕ) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod m), A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) (DyadicRing B)`. -/
theorem mat2_dyadic_noncomm_witness (B : ℕ) :
    ∃ A Bmat : Matrix (Fin 2) (Fin 2) (DyadicRing B), A * Bmat ≠ Bmat * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (DyadicRing B) =>
    dyadicRingToReal B (M 0 0)) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end NoncommutativityWitnesses

#print axioms proj_standard_hyperbolic_gram_zmod
#print axioms proj_split_orthogonal_zmod_refl
#print axioms proj_split_orthogonal_zmod_comp
#print axioms proj_comp_reduce_split_orthogonal_zmod
#print axioms to_profinite_split_orthogonal_injective
#print axioms proj_involution_action_comm
#print axioms standard_hyperbolic_gram_dyadic_symm
#print axioms standard_hyperbolic_gram_dyadic_sq
#print axioms embed_split_orthogonal_factors_through_dyadic
#print axioms embed_z_to_dyadic_injective
#print axioms dyadic_lower_mono
#print axioms dyadic_upper_antitone
#print axioms dyadic_lower_le_upper
#print axioms nested_dyadic_tower_exists_unique_limit
#print axioms real_to_nested_dyadic_contains
#print axioms prefix_limit_deinterleave_proj
#print axioms zmod_two_pow_odometer_compat
#print axioms mat2_int_noncomm_witness
#print axioms mat2_real_noncomm_witness
#print axioms mat2_zmod_noncomm_witness
#print axioms mat2_dyadic_noncomm_witness

end InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge
