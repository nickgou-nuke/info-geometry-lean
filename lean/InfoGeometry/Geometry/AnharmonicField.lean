/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Anharmonic axis permutations over an arbitrary field

The two elementary puncture permutations are extracted from the existing
complex puncture owner.  The action of `Equiv.Perm (Fin 3)` is constructed by
relabeling an affine triple and renormalizing it.  Its composition law follows
from invariance under a second affine normalization.

The action need not be faithful over every field. Faithfulness is proved
separately under `CharZero K`; a point orbit may still have fewer than six values.
-/

namespace InfoGeometry.Geometry.AnharmonicField

/-- The finite affine chart with the two finite punctures removed. -/
abbrev Punctured (K : Type*) [Field K] := {z : K // z ≠ 0 ∧ z ≠ 1}

variable {K : Type*} [Field K]

/-- Exchange the distinguished finite points zero and one. -/
def exchange (z : Punctured K) : Punctured K :=
  ⟨1 - z.1, by
    constructor
    · exact sub_ne_zero.mpr (Ne.symm z.2.2)
    · intro h
      apply z.2.1
      linear_combination -h⟩

/-- Exchange zero and infinity in the affine coordinate. -/
def inversion (z : Punctured K) : Punctured K :=
  ⟨z.1⁻¹, inv_ne_zero z.2.1, by
    intro h
    apply z.2.2
    have h' := congrArg (fun w : K => w⁻¹) h
    simpa only [inv_inv, inv_one] using h'⟩

@[simp] theorem exchange_val (z : Punctured K) : (exchange z).1 = 1 - z.1 := rfl

@[simp] theorem inversion_val (z : Punctured K) : (inversion z).1 = z.1⁻¹ := rfl

@[simp] theorem exchange_exchange (z : Punctured K) :
    exchange (exchange z) = z := by
  apply Subtype.ext
  change 1 - (1 - z.1) = z.1
  ring

@[simp] theorem inversion_inversion (z : Punctured K) :
    inversion (inversion z) = z := by
  apply Subtype.ext
  exact inv_inv z.1

def exchangeEquiv : Equiv.Perm (Punctured K) where
  toFun := exchange
  invFun := exchange
  left_inv := exchange_exchange
  right_inv := exchange_exchange

def inversionEquiv : Equiv.Perm (Punctured K) where
  toFun := inversion
  invFun := inversion
  left_inv := inversion_inversion
  right_inv := inversion_inversion

@[simp] theorem exchangeEquiv_apply (z : Punctured K) :
    exchangeEquiv z = exchange z := rfl

@[simp] theorem inversionEquiv_apply (z : Punctured K) :
    inversionEquiv z = inversion z := rfl

/-- The two elementary puncture exchanges satisfy the braid relation. -/
theorem exchange_inversion_exchange (z : Punctured K) :
    exchange (inversion (exchange z)) = inversion (exchange (inversion z)) := by
  apply Subtype.ext
  change 1 - (1 - z.1)⁻¹ = (1 - z.1⁻¹)⁻¹
  have h1 : 1 - z.1 ≠ 0 := (exchange z).2.1
  have h2 : 1 - z.1⁻¹ ≠ 0 := (exchange (inversion z)).2.1
  have hz : z.1 - 1 ≠ 0 := sub_ne_zero.mpr z.2.2
  field_simp [z.2.1, h1, h2, hz]
  ring

theorem puncture_cycle_cubed (z : Punctured K) :
    exchange (inversion (exchange (inversion (exchange (inversion z))))) = z := by
  rw [exchange_inversion_exchange]
  simp only [inversion_inversion, exchange_exchange]

theorem exchangeEquiv_sq :
    (exchangeEquiv : Equiv.Perm (Punctured K)) * exchangeEquiv = 1 := by
  apply Equiv.ext
  intro z
  exact exchange_exchange z

theorem inversionEquiv_sq :
    (inversionEquiv : Equiv.Perm (Punctured K)) * inversionEquiv = 1 := by
  apply Equiv.ext
  intro z
  exact inversion_inversion z

theorem puncture_permutation_order_three :
    ((exchangeEquiv : Equiv.Perm (Punctured K)) * inversionEquiv) ^ 3 = 1 := by
  apply Equiv.ext
  intro z
  exact puncture_cycle_cubed z

/-- The affine coordinate of the middle label relative to labels zero and two. -/
def coordinate (v : Fin 3 → K) : K := (v 1 - v 0) / (v 2 - v 0)

/-- Affine normalization sends labels zero and two to zero and one when distinct. -/
def normalize (v : Fin 3 → K) : Fin 3 → K :=
  fun i => (v i - v 0) / (v 2 - v 0)

/-- The normalized triple associated with a punctured coordinate. -/
def embed (z : Punctured K) : Fin 3 → K := ![0, z.1, 1]

theorem embed_injective (z : Punctured K) : Function.Injective (embed z) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [embed, z.2.1, z.2.2, Ne.symm z.2.1, Ne.symm z.2.2]

/-- Distinct affine labels give a coordinate away from zero and one. -/
theorem coordinate_mem (v : Fin 3 → K) (hv : Function.Injective v) :
    coordinate v ≠ 0 ∧ coordinate v ≠ 1 := by
  have h20 : v 2 - v 0 ≠ 0 := sub_ne_zero.mpr (hv.ne (by decide))
  have h10 : v 1 - v 0 ≠ 0 := sub_ne_zero.mpr (hv.ne (by decide))
  constructor
  · exact div_ne_zero h10 h20
  · intro h
    have h' : v 1 - v 0 = v 2 - v 0 := by
      simpa only [one_mul] using (div_eq_iff h20).mp h
    have he : v 1 = v 2 := by
      have := congrArg (fun a : K => a + v 0) h'
      simpa only [sub_add_cancel] using this
    exact (by decide : (1 : Fin 3) ≠ 2) (hv he)

def coordinatePoint (v : Fin 3 → K) (hv : Function.Injective v) : Punctured K :=
  ⟨coordinate v, coordinate_mem v hv⟩

@[simp] theorem coordinate_embed (z : Punctured K) : coordinate (embed z) = z.1 := by
  simp [coordinate, embed]

/-- A nondegenerate triple is recovered from its coordinate after normalization. -/
theorem embed_coordinatePoint (v : Fin 3 → K) (hv : Function.Injective v) :
    embed (coordinatePoint v hv) = normalize v := by
  have h20 : v 2 - v 0 ≠ 0 := sub_ne_zero.mpr (hv.ne (by decide))
  funext i
  fin_cases i
  · simp [embed, normalize]
  · rfl
  · simp [embed, normalize, h20]

/-- A second normalization cancels the first, even if the relabeling is not injective. -/
theorem normalize_normalize_comp (v : Fin 3 → K) (f : Fin 3 → Fin 3)
    (h20 : v 2 - v 0 ≠ 0) :
    normalize (normalize v ∘ f) = normalize (v ∘ f) := by
  funext i
  change
    ((v (f i) - v 0) / (v 2 - v 0) - (v (f 0) - v 0) / (v 2 - v 0)) /
        ((v (f 2) - v 0) / (v 2 - v 0) - (v (f 0) - v 0) / (v 2 - v 0)) =
      (v (f i) - v (f 0)) / (v (f 2) - v (f 0))
  rw [← sub_div, ← sub_div]
  have hsub (a b c : K) : (a - c) - (b - c) = a - b := by ring
  rw [hsub, hsub]
  exact div_div_div_cancel_right₀ h20 _ _

/-- Relabel the three axes by inverse precomposition and then renormalize. -/
def axisAction (σ : Equiv.Perm (Fin 3)) (z : Punctured K) : Punctured K :=
  coordinatePoint (embed z ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) ((embed_injective z).comp (σ⁻¹).injective)

@[simp] theorem axisAction_val (σ : Equiv.Perm (Fin 3)) (z : Punctured K) :
    (axisAction σ z).1 = coordinate (embed z ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) := rfl

theorem embed_axisAction (σ : Equiv.Perm (Fin 3)) (z : Punctured K) :
    embed (axisAction σ z) = normalize (embed z ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) :=
  embed_coordinatePoint _ _

theorem axisAction_one (z : Punctured K) : axisAction 1 z = z := by
  apply Subtype.ext
  change coordinate (embed z) = z.1
  exact coordinate_embed z

/-- Relabeling any injective affine triple agrees with the normalized axis action. -/
theorem coordinatePoint_reindex (v : Fin 3 → K) (hv : Function.Injective v)
    (σ : Equiv.Perm (Fin 3)) :
    coordinatePoint (v ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) (hv.comp (σ⁻¹).injective) =
      axisAction σ (coordinatePoint v hv) := by
  have h20 : v 2 - v 0 ≠ 0 := sub_ne_zero.mpr (hv.ne (by decide))
  apply Subtype.ext
  change coordinate (v ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) = coordinate (embed (coordinatePoint v hv) ∘ (σ⁻¹ : Equiv.Perm (Fin 3)))
  rw [embed_coordinatePoint]
  change normalize (v ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) 1 = normalize (normalize v ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) 1
  rw [normalize_normalize_comp _ _ h20]

/-- Composition follows from affine normalization, with the native permutation product. -/
theorem axisAction_mul (σ τ : Equiv.Perm (Fin 3)) (z : Punctured K) :
    axisAction (σ * τ) z = axisAction σ (axisAction τ z) := by
  have hv : Function.Injective (embed z ∘ (τ⁻¹ : Equiv.Perm (Fin 3))) :=
    (embed_injective z).comp (τ⁻¹).injective
  have h20 : (embed z ∘ (τ⁻¹ : Equiv.Perm (Fin 3))) 2 - (embed z ∘ (τ⁻¹ : Equiv.Perm (Fin 3))) 0 ≠ 0 :=
    sub_ne_zero.mpr (hv.ne (by decide))
  have hcomp : embed z ∘ ((σ * τ)⁻¹ : Equiv.Perm (Fin 3)) = (embed z ∘ (τ⁻¹ : Equiv.Perm (Fin 3))) ∘ (σ⁻¹ : Equiv.Perm (Fin 3)) := by
    funext i
    simp only [Function.comp_apply, mul_inv_rev, Equiv.Perm.mul_apply]
  apply Subtype.ext
  change coordinate (embed z ∘ ((σ * τ)⁻¹ : Equiv.Perm (Fin 3))) =
    coordinate (embed (axisAction τ z) ∘ (σ⁻¹ : Equiv.Perm (Fin 3)))
  rw [embed_axisAction]
  change normalize (embed z ∘ ((σ * τ)⁻¹ : Equiv.Perm (Fin 3))) 1 =
    normalize (normalize (embed z ∘ (τ⁻¹ : Equiv.Perm (Fin 3))) ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) 1
  rw [hcomp, normalize_normalize_comp _ _ h20]

instance axisMulAction : MulAction (Equiv.Perm (Fin 3)) (Punctured K) where
  smul := axisAction
  one_smul := axisAction_one
  mul_smul := axisAction_mul

/-- The action as a native homomorphism into permutations of the punctured field. -/
def axisPermHom : Equiv.Perm (Fin 3) →* Equiv.Perm (Punctured K) :=
  MulAction.toPermHom (Equiv.Perm (Fin 3)) (Punctured K)

@[simp] theorem axisPermHom_apply (σ : Equiv.Perm (Fin 3)) (z : Punctured K) :
    axisPermHom σ z = axisAction σ z := rfl

/-- Swapping the two normalization endpoints sends the coordinate to `1-z`. -/
theorem axisAction_swap_zero_two (z : Punctured K) :
    axisAction (Equiv.swap (0 : Fin 3) 2) z = exchange z := by
  apply Subtype.ext
  change coordinate (embed z ∘ ((Equiv.swap (0 : Fin 3) 2)⁻¹ : Equiv.Perm (Fin 3))) = 1 - z.1
  simp [coordinate, embed, Function.comp_apply, Equiv.swap_apply_def]
  ring

/-- Swapping the numerator and denominator labels sends the coordinate to its inverse. -/
theorem axisAction_swap_one_two (z : Punctured K) :
    axisAction (Equiv.swap (1 : Fin 3) 2) z = inversion z := by
  apply Subtype.ext
  change coordinate (embed z ∘ ((Equiv.swap (1 : Fin 3) 2)⁻¹ : Equiv.Perm (Fin 3))) = z.1⁻¹
  simp [coordinate, embed, Function.comp_apply, Equiv.swap_apply_def]

/-- The third transposition has the distinct formula `z/(z-1)`. -/
theorem axisAction_swap_zero_one_val (z : Punctured K) :
    (axisAction (Equiv.swap (0 : Fin 3) 1) z).1 = z.1 / (z.1 - 1) := by
  change coordinate (embed z ∘ ((Equiv.swap (0 : Fin 3) 1)⁻¹ : Equiv.Perm (Fin 3))) = z.1 / (z.1 - 1)
  simp [coordinate, embed, Function.comp_apply, Equiv.swap_apply_def]
  field_simp [sub_ne_zero.mpr z.2.2, sub_ne_zero.mpr (Ne.symm z.2.2)]
  ring

theorem axisPermHom_swap_zero_two :
    axisPermHom (K := K) (Equiv.swap (0 : Fin 3) 2) = exchangeEquiv := by
  apply Equiv.ext
  intro z
  exact axisAction_swap_zero_two z

theorem axisPermHom_swap_one_two :
    axisPermHom (K := K) (Equiv.swap (1 : Fin 3) 2) = inversionEquiv := by
  apply Equiv.ext
  intro z
  exact axisAction_swap_one_two z

/-- The six possible permutations of three labels, in the chosen generator order. -/
theorem axis_permutation_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 2 * Equiv.swap 1 2 ∨
      σ = Equiv.swap 1 2 * Equiv.swap 0 2 ∨ σ = Equiv.swap 0 1 := by
  exact (by decide : ∀ σ : Equiv.Perm (Fin 3),
    σ = 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 2 * Equiv.swap 1 2 ∨
      σ = Equiv.swap 1 2 * Equiv.swap 0 2 ∨ σ = Equiv.swap 0 1) σ

theorem swap_zero_one_eq :
    Equiv.swap (0 : Fin 3) 1 = Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 0 2 := by
  decide

/-- The coordinate orbit is the set of six expressions; coincidences are allowed. -/
theorem axis_orbit_values (z : Punctured K) :
    Set.range (fun σ : Equiv.Perm (Fin 3) => (axisAction σ z).1) =
      {z.1, 1 - z.1, z.1⁻¹, 1 - z.1⁻¹, (1 - z.1)⁻¹, z.1 / (z.1 - 1)} := by
  ext w
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    rcases axis_permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (congrArg Subtype.val (axisAction_one z))
    · exact Or.inr (Or.inl (congrArg Subtype.val (axisAction_swap_zero_two z)))
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val (axisAction_swap_one_two z))))
    · right; right; right; left
      rw [axisAction_mul, axisAction_swap_zero_two, axisAction_swap_one_two]
      rfl
    · right; right; right; right; left
      rw [axisAction_mul, axisAction_swap_one_two, axisAction_swap_zero_two]
      rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (axisAction_swap_zero_one_val z)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, congrArg Subtype.val (axisAction_one z)⟩
    · exact ⟨Equiv.swap 0 2, congrArg Subtype.val (axisAction_swap_zero_two z)⟩
    · exact ⟨Equiv.swap 1 2, congrArg Subtype.val (axisAction_swap_one_two z)⟩
    · refine ⟨Equiv.swap 0 2 * Equiv.swap 1 2, ?_⟩
      rw [axisAction_mul, axisAction_swap_zero_two, axisAction_swap_one_two]
      rfl
    · refine ⟨Equiv.swap 1 2 * Equiv.swap 0 2, ?_⟩
      rw [axisAction_mul, axisAction_swap_one_two, axisAction_swap_zero_two]
      rfl
    · exact ⟨Equiv.swap 0 1, axisAction_swap_zero_one_val z⟩

/-- The native axis action has exactly the subgroup generated by exchange and inversion. -/
theorem axisPermHom_range_eq_closure :
    (axisPermHom (K := K)).range =
      Subgroup.closure {exchangeEquiv, inversionEquiv} := by
  apply le_antisymm
  · have hs : exchangeEquiv ∈
        Subgroup.closure ({exchangeEquiv, inversionEquiv} : Set (Equiv.Perm (Punctured K))) :=
      Subgroup.subset_closure (by simp)
    have ht : inversionEquiv ∈
        Subgroup.closure ({exchangeEquiv, inversionEquiv} : Set (Equiv.Perm (Punctured K))) :=
      Subgroup.subset_closure (by simp)
    rintro g ⟨σ, rfl⟩
    rcases axis_permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [map_one] using (Subgroup.one_mem
        (Subgroup.closure ({exchangeEquiv, inversionEquiv} : Set (Equiv.Perm (Punctured K)))))
    · simpa only [axisPermHom_swap_zero_two] using hs
    · simpa only [axisPermHom_swap_one_two] using ht
    · simpa only [map_mul, axisPermHom_swap_zero_two, axisPermHom_swap_one_two] using
        Subgroup.mul_mem _ hs ht
    · simpa only [map_mul, axisPermHom_swap_zero_two, axisPermHom_swap_one_two] using
        Subgroup.mul_mem _ ht hs
    · rw [swap_zero_one_eq, map_mul, map_mul, axisPermHom_swap_zero_two,
        axisPermHom_swap_one_two]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hs ht) hs
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact ⟨Equiv.swap 0 2, axisPermHom_swap_zero_two⟩
    · have h : g = inversionEquiv := Set.mem_singleton_iff.mp hg
      subst g
      exact ⟨Equiv.swap 1 2, axisPermHom_swap_one_two⟩

/-- In characteristic zero, one coordinate separates all six axis permutations. -/
theorem axisPermHom_injective [CharZero K] :
    Function.Injective (axisPermHom (K := K)) := by
  let z : Punctured K := ⟨3, by constructor <;> norm_num⟩
  intro σ τ h
  have hv := congrArg (fun g : Equiv.Perm (Punctured K) => (g z).1) h
  rcases axis_permutation_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases axis_permutation_cases τ with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (exfalso
       simp only [axisPermHom_apply, axisAction_mul, axisAction_one,
         axisAction_swap_zero_two, axisAction_swap_one_two,
         axisAction_swap_zero_one_val] at hv
       norm_num [z, exchange, inversion] at hv)

/-- The faithful action identifies the native symmetric group with its image. -/
noncomputable def axisPermEquivRange [CharZero K] :
    Equiv.Perm (Fin 3) ≃* (axisPermHom (K := K)).range :=
  MonoidHom.ofInjective axisPermHom_injective

end InfoGeometry.Geometry.AnharmonicField
