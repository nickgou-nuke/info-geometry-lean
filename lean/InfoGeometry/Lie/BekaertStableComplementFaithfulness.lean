/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Normalizer

/-!
# Stable-complement faithfulness for infinitesimal isotropy

For a Lie subalgebra `h ≤ g`, the action of `h` on `g / h` has kernel consisting of
those `k ∈ h` for which `[k, x] ∈ h` for every `x ∈ g`. When the adjoint `h`-module
`g` admits an `h`-stable complementary Lie submodule `m` (`h ⊔ m = ⊤`, `h ⊓ m = ⊥`)
and the pair `(g, h)` is effective (`∀ I : LieIdeal R g, I ≤ h → I = ⊥`), this
kernel vanishes and the quotient isotropy representation on `g / h` is faithful.
-/

noncomputable section

namespace InfoGeometry.Lie.BekaertStableComplementFaithfulness

variable {R : Type*} [CommRing R]
variable {g : Type*} [LieRing g] [LieAlgebra R g]

/-- The isotropy-kernel carrier inside `g`: elements in `h` whose adjoint action sends all of
`g` into `h`. -/
def isotropyKernelSubmodule (h : LieSubalgebra R g) : Submodule R g where
  carrier := {x | x ∈ h ∧ ∀ y : g, ⁅x, y⁆ ∈ h}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine ⟨h.add_mem hx.1 hy.1, ?_⟩
    intro z
    rw [add_lie]
    exact h.add_mem (hx.2 z) (hy.2 z)
  smul_mem' := by
    intro c x hx
    refine ⟨h.smul_mem c hx.1, ?_⟩
    intro y
    rw [smul_lie]
    exact h.smul_mem c (hx.2 y)

/-- The isotropy kernel is an ambient Lie ideal when `g = h ⊕ m` and `m` is stable under the
adjoint action of `h`. -/
def isotropyKernelIdeal (h : LieSubalgebra R g) (m : LieSubmodule R h g)
    (hspan : h.toSubmodule ⊔ (m : Submodule R g) = ⊤)
    (hdisjoint : h.toSubmodule ⊓ (m : Submodule R g) = ⊥) : LieIdeal R g :=
  { isotropyKernelSubmodule h with
    lie_mem := by
      intro a x hx
      rcases Submodule.mem_sup.mp (hspan ▸ (Submodule.mem_top : a ∈ (⊤ : Submodule R g))) with
        ⟨u, hu, v, hv, huv⟩
      have hxvM : ⁅(⟨x, hx.1⟩ : h), v⁆ ∈ m := m.lie_mem hv
      have hxvH : ⁅x, v⁆ ∈ h := hx.2 v
      have hxvZero : ⁅x, v⁆ = 0 := by
        have hmem : ⁅x, v⁆ ∈ h.toSubmodule ⊓ (m : Submodule R g) := ⟨hxvH, hxvM⟩
        simpa [hdisjoint] using hmem
      have hvxZero : ⁅v, x⁆ = 0 := by
        have hskew := lie_skew v x
        calc
          ⁅v, x⁆ = -⁅x, v⁆ := hskew.symm
          _ = 0 := by simp [hxvZero]
      have haxEq : ⁅a, x⁆ = ⁅u, x⁆ := by
        rw [← huv, add_lie, hvxZero, add_zero]
      refine ⟨?_, ?_⟩
      · rw [haxEq]
        exact h.lie_mem hu hx.1
      · intro y
        rw [haxEq]
        have hu_xy : ⁅u, ⁅x, y⁆⁆ ∈ h := h.lie_mem hu (hx.2 y)
        have hx_uy : ⁅x, ⁅u, y⁆⁆ ∈ h := hx.2 ⁅u, y⁆
        have hJacobiRearranged : ⁅⁅u, x⁆, y⁆ = ⁅u, ⁅x, y⁆⁆ - ⁅x, ⁅u, y⁆⁆ := by
          calc
            ⁅⁅u, x⁆, y⁆ = (⁅⁅u, x⁆, y⁆ + ⁅x, ⁅u, y⁆⁆) - ⁅x, ⁅u, y⁆⁆ := by simp
            _ = ⁅u, ⁅x, y⁆⁆ - ⁅x, ⁅u, y⁆⁆ := by rw [← leibniz_lie u x y]
        rw [hJacobiRearranged]
        exact h.sub_mem hu_xy hx_uy
  }

/-- In an effective Lie algebra pair with an invariant direct complement, every element of the
isotropy algebra acting trivially on `g/h` is zero. -/
theorem isotropy_kernel_eq_zero (h : LieSubalgebra R g) (m : LieSubmodule R h g)
    (hspan : h.toSubmodule ⊔ (m : Submodule R g) = ⊤)
    (hdisjoint : h.toSubmodule ⊓ (m : Submodule R g) = ⊥)
    (heffective : ∀ I : LieIdeal R g,
      (I : Submodule R g) ≤ h.toSubmodule → I = ⊥)
    (k : g) (hk : k ∈ h)
    (hkact : ∀ x : g, ⁅k, x⁆ ∈ h) : k = 0 := by
  let I := isotropyKernelIdeal h m hspan hdisjoint
  have hkI : k ∈ I := ⟨hk, hkact⟩
  have hI : I = ⊥ := heffective I (by
    intro x hx
    exact hx.1)
  have hkbot : k ∈ (⊥ : LieIdeal R g) := hI ▸ hkI
  exact (Submodule.mem_bot R).mp hkbot

/-- The quotient isotropy representation on `g/h` is faithful under the stable-complement and
effectivity hypotheses. -/
theorem quotient_isotropy_isFaithful (h : LieSubalgebra R g) (m : LieSubmodule R h g)
    (hspan : h.toSubmodule ⊔ (m : Submodule R g) = ⊤)
    (hdisjoint : h.toSubmodule ⊓ (m : Submodule R g) = ⊥)
    (heffective : ∀ I : LieIdeal R g,
      (I : Submodule R g) ≤ h.toSubmodule → I = ⊥) :
    LieModule.IsFaithful R h (g ⧸ h.toLieSubmodule) := by
  rw [LieModule.isFaithful_iff']
  intro k hkact
  apply Subtype.ext
  apply isotropy_kernel_eq_zero h m hspan hdisjoint heffective (k : g) k.property
  intro x
  have hzero : (LieSubmodule.Quotient.mk' h.toLieSubmodule ⁅(k : g), x⁆) = 0 := by
    have htriv := hkact (LieSubmodule.Quotient.mk' h.toLieSubmodule x)
    change ⁅k, LieSubmodule.Quotient.mk' h.toLieSubmodule x⁆ = 0 at htriv
    rw [← LieModuleHom.map_lie] at htriv
    change (LieSubmodule.Quotient.mk' h.toLieSubmodule ⁅(k : g), x⁆) = 0 at htriv
    exact htriv
  exact (LieSubmodule.Quotient.mk_eq_zero (N := h.toLieSubmodule)).mp hzero

end InfoGeometry.Lie.BekaertStableComplementFaithfulness
