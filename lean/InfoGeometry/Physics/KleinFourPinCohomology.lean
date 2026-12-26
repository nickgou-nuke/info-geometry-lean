/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.KleinFourPinCohomology

abbrev F₂ := ZMod 2
abbrev V4 := F₂ × F₂

def pV4 : V4 := (1, 0)
def tV4 : V4 := (0, 1)
def ptV4 : V4 := (1, 1)

/-- Normalized binary 2-cocycle (multiplier) on the Klein four-group `V₄ = F₂ × F₂`. -/
structure V4Multiplier where
  c : V4 → V4 → F₂
  left_zero : ∀ g, c 0 g = 0
  right_zero : ∀ g, c g 0 = 0
  law : ∀ g h k, c (g + h) k + c g h = c h k + c g (h + k)

/-- The three independent binary reflection invariants `(α, β, γ)`:
- `α = c(p, p)` (`p̃² = (-1)^α`)
- `β = c(t, t)` (`t̃² = (-1)^β`)
- `γ = c(p, t) + c(t, p)` (`p̃ t̃ = (-1)^γ t̃ p̃`). -/
def invAlpha (u : V4Multiplier) : F₂ := u.c pV4 pV4
def invBeta (u : V4Multiplier) : F₂ := u.c tV4 tV4
def invGamma (u : V4Multiplier) : F₂ := u.c pV4 tV4 + u.c tV4 pV4

def invariants (u : V4Multiplier) : F₂ × F₂ × F₂ :=
  (invAlpha u, invBeta u, invGamma u)

/-- Standard bilinear representative for class `(α, β, γ) ∈ F₂³`. -/
def canonicalV4 (α β γ : F₂) : V4Multiplier where
  c g h := α * g.1 * h.1 + β * g.2 * h.2 + γ * g.1 * h.2
  left_zero g := by simp
  right_zero g := by simp
  law g h k := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring

@[simp] theorem invariants_canonicalV4 (α β γ : F₂) :
    invariants (canonicalV4 α β γ) = (α, β, γ) := by
  simp [invariants, invAlpha, invBeta, invGamma, canonicalV4, pV4, tV4]

/-- Normalized binary 2-coboundary `δb(g, h) = b(g) + b(h) + b(g + h)` on `V₄`. -/
def IsCoboundary (u : V4Multiplier) : Prop :=
  ∃ b : V4 → F₂, b 0 = 0 ∧ ∀ g h : V4, u.c g h = b g + b h + b (g + h)

/-- Difference of two `V₄` multipliers (subtraction = addition in `F₂`). -/
def diff (u v : V4Multiplier) : V4Multiplier where
  c g h := u.c g h + v.c g h
  left_zero g := by rw [u.left_zero, v.left_zero, add_zero]
  right_zero g := by rw [u.right_zero, v.right_zero, add_zero]
  law g h k := by
    have h1 := u.law g h k
    have h2 := v.law g h k
    calc
      (u.c (g + h) k + v.c (g + h) k) + (u.c g h + v.c g h)
        = (u.c (g + h) k + u.c g h) + (v.c (g + h) k + v.c g h) := by ring
      _ = (u.c h k + u.c g (h + k)) + (v.c h k + v.c g (h + k)) := by rw [h1, h2]
      _ = (u.c h k + v.c h k) + (u.c g (h + k) + v.c g (h + k)) := by ring

theorem invariants_diff (u v : V4Multiplier) :
    invariants (diff u v) =
      (invAlpha u + invAlpha v, invBeta u + invBeta v, invGamma u + invGamma v) := by
  simp only [invariants, invAlpha, invBeta, invGamma, diff]
  ext <;> ring

private theorem f2_add_self (x : F₂) : x + x = 0 := by
  calc
    x + x = (2 : F₂) * x := (two_mul x).symm
    _ = (0 : F₂) * x := by rw [show (2 : F₂) = 0 from rfl]
    _ = 0 := zero_mul x

private theorem f2_eq_of_add_eq_zero {x y : F₂} (h : x + y = 0) : x = y := by
  calc
    x = x + 0 := (add_zero x).symm
    _ = x + (x + y) := by rw [h]
    _ = (x + x) + y := (add_assoc x x y).symm
    _ = 0 + y := by rw [f2_add_self x]
    _ = y := zero_add y

private theorem p_add_p : pV4 + pV4 = 0 := by decide
private theorem t_add_t : tV4 + tV4 = 0 := by decide
private theorem p_add_t : pV4 + tV4 = ptV4 := by decide
private theorem t_add_p : tV4 + pV4 = ptV4 := by decide
private theorem p_add_pt : pV4 + ptV4 = tV4 := by decide
private theorem pt_add_p : ptV4 + pV4 = tV4 := by decide
private theorem t_add_pt : tV4 + ptV4 = pV4 := by decide
private theorem pt_add_t : ptV4 + tV4 = pV4 := by decide
private theorem pt_add_pt : ptV4 + ptV4 = 0 := by decide

theorem invariants_coboundary_zero (u : V4Multiplier) (hc : IsCoboundary u) :
    invariants u = (0, 0, 0) := by
  rcases hc with ⟨b, hb0, hb⟩
  have hpp : invAlpha u = 0 := by
    unfold invAlpha
    rw [hb, p_add_p, hb0, add_zero, f2_add_self]
  have htt : invBeta u = 0 := by
    unfold invBeta
    rw [hb, t_add_t, hb0, add_zero, f2_add_self]
  have hpt : invGamma u = 0 := by
    unfold invGamma
    rw [hb pV4 tV4, hb tV4 pV4, p_add_t, t_add_p]
    calc
      (b pV4 + b tV4 + b ptV4) + (b tV4 + b pV4 + b ptV4)
        = (b pV4 + b pV4) + (b tV4 + b tV4) + (b ptV4 + b ptV4) := by ring
      _ = 0 := by simp [f2_add_self]
  simp [invariants, hpp, htt, hpt]

/-- Any normalized `V₄` 2-cocycle with vanishing `(α, β, γ)` is a coboundary.
Explicit trivializing 1-cochain: `b(0)=0, b(p)=0, b(t)=0, b(p+t)=c(p,t)`. -/
theorem invariants_zero_imp_coboundary (u : V4Multiplier)
    (h : invariants u = (0, 0, 0)) : IsCoboundary u := by
  have hpp : u.c pV4 pV4 = 0 := congrArg Prod.fst h
  have htt : u.c tV4 tV4 = 0 := congrArg (fun x => x.2.1) h
  have hgam : u.c pV4 tV4 + u.c tV4 pV4 = 0 := congrArg (fun x => x.2.2) h
  have hsym : u.c tV4 pV4 = u.c pV4 tV4 := (f2_eq_of_add_eq_zero hgam).symm
  -- Cocycle consequences for entries involving pt = p + t:
  have h_p_pt : u.c pV4 ptV4 = u.c pV4 tV4 := by
    have hl := u.law pV4 pV4 tV4
    rw [p_add_p, u.left_zero, hpp, add_zero, p_add_t] at hl
    exact (f2_eq_of_add_eq_zero hl.symm).symm
  have h_pt_p : u.c ptV4 pV4 = u.c pV4 tV4 := by
    have hl := u.law pV4 tV4 pV4
    rw [p_add_t, t_add_p, hsym, h_p_pt] at hl
    have := congrArg (· + u.c pV4 tV4) hl
    calc
      u.c ptV4 pV4 = u.c ptV4 pV4 + (u.c pV4 tV4 + u.c pV4 tV4) := by rw [f2_add_self, add_zero]
      _ = u.c ptV4 pV4 + u.c pV4 tV4 + u.c pV4 tV4 := by ring
      _ = u.c pV4 tV4 + u.c pV4 tV4 + u.c pV4 tV4 := this
      _ = (u.c pV4 tV4 + u.c pV4 tV4) + u.c pV4 tV4 := by ring
      _ = u.c pV4 tV4 := by rw [f2_add_self, zero_add]
  have h_t_pt : u.c tV4 ptV4 = u.c pV4 tV4 := by
    have hl := u.law tV4 tV4 pV4
    rw [t_add_t, u.left_zero, htt, add_zero, t_add_p, hsym] at hl
    exact (f2_eq_of_add_eq_zero hl.symm).symm
  have h_pt_t : u.c ptV4 tV4 = u.c pV4 tV4 := by
    have hl := u.law pV4 tV4 tV4
    rw [p_add_t, htt, t_add_t, u.right_zero, zero_add] at hl
    exact f2_eq_of_add_eq_zero hl
  have h_pt_pt : u.c ptV4 ptV4 = 0 := by
    have hl := u.law pV4 tV4 ptV4
    rw [p_add_t, t_add_pt, h_t_pt, hpp, add_zero] at hl
    have := congrArg (· + u.c pV4 tV4) hl
    calc
      u.c ptV4 ptV4 = u.c ptV4 ptV4 + (u.c pV4 tV4 + u.c pV4 tV4) := by rw [f2_add_self, add_zero]
      _ = u.c ptV4 ptV4 + u.c pV4 tV4 + u.c pV4 tV4 := by ring
      _ = u.c pV4 tV4 + u.c pV4 tV4 := this
      _ = 0 := f2_add_self _
  let b : V4 → F₂ := fun g => if g = ptV4 then u.c pV4 tV4 else 0
  have hb0 : b (0, 0) = 0 := by simp [b, ptV4]
  have hbp : b (1, 0) = 0 := by simp [b, ptV4]
  have hbt : b (0, 1) = 0 := by simp [b, ptV4]
  have hbpt : b (1, 1) = u.c pV4 tV4 := by simp [b, ptV4]
  refine ⟨b, hb0, ?_⟩
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  have hz : ∀ x : F₂, x + 0 = x := add_zero
  fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂
  · change u.c 0 0 = b (0,0) + b (0,0) + b (0,0); rw [u.left_zero, hb0]; simp
  · change u.c 0 tV4 = b (0,0) + b (0,1) + b (0,1); rw [u.left_zero, hb0, hbt]; simp
  · change u.c 0 pV4 = b (0,0) + b (1,0) + b (1,0); rw [u.left_zero, hb0, hbp]; simp
  · change u.c 0 ptV4 = b (0,0) + b (1,1) + b (1,1); rw [u.left_zero, hb0, hbpt, zero_add, f2_add_self]
  · change u.c tV4 0 = b (0,1) + b (0,0) + b (0,1); rw [u.right_zero, hb0, hbt]; simp
  · change u.c tV4 tV4 = b (0,1) + b (0,1) + b (0,0); rw [htt, hb0, hbt]; simp
  · change u.c tV4 pV4 = b (0,1) + b (1,0) + b (1,1); rw [hsym, hbt, hbp, hbpt]; simp
  · change u.c tV4 ptV4 = b (0,1) + b (1,1) + b (1,0); rw [h_t_pt, hbt, hbp, hbpt]; simp
  · change u.c pV4 0 = b (1,0) + b (0,0) + b (1,0); rw [u.right_zero, hb0, hbp]; simp
  · change u.c pV4 tV4 = b (1,0) + b (0,1) + b (1,1); rw [hbp, hbt, hbpt]; simp
  · change u.c pV4 pV4 = b (1,0) + b (1,0) + b (0,0); rw [hpp, hbp, hb0]; simp
  · change u.c pV4 ptV4 = b (1,0) + b (1,1) + b (0,1); rw [h_p_pt, hbp, hbt, hbpt]; simp
  · change u.c ptV4 0 = b (1,1) + b (0,0) + b (1,1); rw [u.right_zero, hb0, hbpt, add_zero, f2_add_self]
  · change u.c ptV4 tV4 = b (1,1) + b (0,1) + b (1,0); rw [h_pt_t, hbp, hbt, hbpt]; simp
  · change u.c ptV4 pV4 = b (1,1) + b (1,0) + b (0,1); rw [h_pt_p, hbp, hbt, hbpt]; simp
  · change u.c ptV4 ptV4 = b (1,1) + b (1,1) + b (0,0); rw [h_pt_pt, hb0, hbpt, add_zero, f2_add_self]

theorem invariants_zero_iff_coboundary (u : V4Multiplier) :
    IsCoboundary u ↔ invariants u = (0, 0, 0) :=
  ⟨invariants_coboundary_zero u, invariants_zero_imp_coboundary u⟩

/-- **Classification of binary central extensions of `V₄` (`H²(V₄; F₂) ≅ F₂³`):**
every normalized `V₄` multiplier is cohomologous to a unique standard representative
`canonicalV4 α β γ`, namely `(α, β, γ) = invariants u`. -/
theorem v4_cohomology_classification (u : V4Multiplier) :
    ∃! t : F₂ × F₂ × F₂, IsCoboundary (diff u (canonicalV4 t.1 t.2.1 t.2.2)) := by
  refine ⟨invariants u, ?_, ?_⟩
  · dsimp only
    rw [invariants_zero_iff_coboundary, invariants_diff]
    have hcan := invariants_canonicalV4 (invAlpha u) (invBeta u) (invGamma u)
    have h1 : invAlpha (canonicalV4 (invAlpha u) (invBeta u) (invGamma u)) = invAlpha u :=
      congrArg Prod.fst hcan
    have h2 : invBeta (canonicalV4 (invAlpha u) (invBeta u) (invGamma u)) = invBeta u :=
      congrArg (fun x => x.2.1) hcan
    have h3 : invGamma (canonicalV4 (invAlpha u) (invBeta u) (invGamma u)) = invGamma u :=
      congrArg (fun x => x.2.2) hcan
    change (invAlpha u + invAlpha (canonicalV4 (invAlpha u) (invBeta u) (invGamma u)),
            invBeta u + invBeta (canonicalV4 (invAlpha u) (invBeta u) (invGamma u)),
            invGamma u + invGamma (canonicalV4 (invAlpha u) (invBeta u) (invGamma u))) = (0, 0, 0)
    rw [h1, h2, h3, f2_add_self, f2_add_self, f2_add_self]
  · rintro ⟨α, β, γ⟩ h
    rw [invariants_zero_iff_coboundary, invariants_diff] at h
    have h1 : invAlpha u = α := by
      have := congrArg Prod.fst h
      simp [invAlpha, canonicalV4, pV4] at this
      exact f2_eq_of_add_eq_zero this
    have h2 : invBeta u = β := by
      have := congrArg (fun x => x.2.1) h
      simp [invBeta, canonicalV4, tV4] at this
      exact f2_eq_of_add_eq_zero this
    have h3 : invGamma u = γ := by
      have := congrArg (fun x => x.2.2) h
      simp [invGamma, canonicalV4, pV4, tV4] at this
      exact f2_eq_of_add_eq_zero this
    simp [invariants, h1, h2, h3]

instance : Inhabited V4Multiplier := ⟨canonicalV4 0 0 0⟩

end InfoGeometry.Physics.KleinFourPinCohomology
