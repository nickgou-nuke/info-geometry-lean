/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DeterminantPeirceConnection

/-!
# Berezinian Braid Character and Multipliers

Signed Artin generator words, adjacent and remote braid relations, writhe characters,
projective multiplier invariance, and combined Pin–Weyl–braid frame factors.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.BerezinianBraidCharacter
open CyclicEquivariantBerezinian WeylBerezinianCharacter
open DeterminantBerezinianLineBundle

section Words
variable {G : Type*} [Group G]

/-- Signed Artin generator words. Adjacent relations are imposed on
their representation, not inferred from arbitrary spectral sheets. -/
abbrev Word (n : ℕ) := List (Fin n × Bool)

def letter {n : ℕ} (U : Fin n → G) (s : Fin n × Bool) : G :=
  if s.2 then U s.1 else (U s.1)⁻¹

def exponent {n : ℕ} (s : Fin n × Bool) : ℤ := if s.2 then 1 else -1

def wordValue {n : ℕ} (U : Fin n → G) : Word n → G
  | [] => 1
  | s::w => letter U s * wordValue U w

def writhe {n : ℕ} : Word n → ℤ
  | [] => 0
  | s::w => exponent s + writhe w

theorem wordValue_append {n : ℕ} (U : Fin n → G) (u v : Word n) :
    wordValue U (u++v)=wordValue U u*wordValue U v := by
  induction u with
  | nil => simp [wordValue]
  | cons s u ih => simp [wordValue, ih, mul_assoc]

theorem writhe_append {n : ℕ} (u v : Word n) :
    writhe (u++v)=writhe u+writhe v := by
  induction u with
  | nil => simp [writhe]
  | cons s u ih => simp [writhe, ih, add_assoc]

/-- Artin's adjacent braid equation, plus remote commutation. Here n
is the number of generators (n+1 strands). -/
structure ArtinRelations {n : ℕ} (U : Fin n → G) : Prop where
  adjacent : ∀ i j, j.val=i.val+1 → U i*U j*U i=U j*U i*U j
  remote : ∀ i j, i.val+1<j.val → U i*U j=U j*U i

variable {H : Type*} [CommGroup H]

/-- Any abelian character of adjacent Artin generators is the same. -/
theorem adjacent_character {n : ℕ} (U : Fin n → G) (h : ArtinRelations U)
    (chi : G →* H) (i j : Fin n) (hij : j.val=i.val+1) :
    chi (U i)=chi (U j) := by
  have hh := congrArg chi (h.adjacent i j hij)
  simp only [map_mul] at hh
  have ee : (chi (U i)*chi (U j))*chi (U i) =
      (chi (U i)*chi (U j))*chi (U j) := by
    simpa only [mul_comm (chi (U j)) (chi (U i))] using hh
  exact mul_left_cancel ee

/-- Propagate equality along the line of adjacent generators. -/
theorem all_generator_characters {n : ℕ} (U : Fin (n+1) → G)
    (h : ArtinRelations U) (chi : G →* H) (i : Fin (n+1)) :
    chi (U i)=chi (U 0) := by
  have step : ∀ k : ℕ, ∀ hk : k<n+1,
      chi (U ⟨k,hk⟩)=chi (U 0) := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hk' : k<n+1 := by omega
      exact (adjacent_character U h chi ⟨k,hk'⟩ ⟨k+1,hk⟩ rfl).symm.trans (ih hk')
  exact step i.val i.isLt

theorem word_character {n : ℕ} (U : Fin n → G) (chi : G →* H) (d : H)
    (hd : ∀ i, chi (U i)=d) (w : Word n) :
    chi (wordValue U w)=d^writhe w := by
  induction w with
  | nil => simp [wordValue, writhe]
  | cons s w ih =>
    rw [wordValue, map_mul, ih, writhe, zpow_add]
    rcases s with ⟨i,k⟩
    cases k <;> simp [letter, exponent, hd]

theorem artin_writhe_character {n : ℕ} (U : Fin (n+1) → G)
    (h : ArtinRelations U) (chi : G →* H) (w : Word (n+1)) :
    chi (wordValue U w)=(chi (U 0))^writhe w :=
  word_character U chi _ (all_generator_characters U h chi) w

end Words

section MatrixCharacter
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Native determinant homomorphism on certified invertible matrices. -/
def determinantUnits (a : Type*) [Fintype a] [DecidableEq a] :
    (Matrix a a ℝ)ˣ →* ℝˣ := Units.map Matrix.detMonoidHom

/-- Graded determinant ratio as a genuine group character. -/
def berezinianUnits :
    ((Matrix a a ℝ)ˣ × (Matrix b b ℝ)ˣ) →* ℝˣ where
  toFun g := determinantUnits a g.1 / determinantUnits b g.2
  map_one' := by simp
  map_mul' x y := by
    change determinantUnits a (x.1*y.1) / determinantUnits b (x.2*y.2) = _
    simp only [map_mul, div_eq_mul_inv, mul_inv_rev]
    ac_rfl

theorem graded_artin_writhe {n : ℕ}
    (U : Fin (n+1) → ((Matrix a a ℝ)ˣ × (Matrix b b ℝ)ˣ))
    (h : ArtinRelations U) (w : Word (n+1)) :
    berezinianUnits (wordValue U w)=(berezinianUnits (U 0))^writhe w :=
  artin_writhe_character U h berezinianUnits w

end MatrixCharacter

section Multipliers
variable {G : Type*} [Group G]

/-- A scalar projective character in real units. This fixes the
convention for the central two-cocycle. -/
structure ProjectiveLine (G : Type*) [Group G] where
  lift : G → ℝˣ
  multiplier : G → G → ℝˣ
  product : ∀ g h, lift g*lift h=multiplier g h*lift (g*h)

theorem multiplier_cocycle (L : ProjectiveLine G) (g h k : G) :
    L.multiplier g h*L.multiplier (g*h) k =
      L.multiplier h k*L.multiplier g (h*k) := by
  apply mul_right_cancel (b := L.lift (g*(h*k)))
  calc
    _ = L.lift g*L.lift h*L.lift k := by
      rw [← mul_assoc g h k]
      rw [mul_assoc, ← L.product, ← mul_assoc, ← L.product]
    _ = _ := by
      rw [mul_assoc (L.lift g), L.product h k, mul_left_comm,
        L.product g (h*k), ← mul_assoc]

/-- An honest character changes line holonomy but not its obstruction
class. The character can be a braid determinant or a Weyl character
when it is defined on the same transport group. -/
def twist (L : ProjectiveLine G) (chi : G →* ℝˣ) : ProjectiveLine G where
  lift g := L.lift g*chi g
  multiplier := L.multiplier
  product g h := by
    calc
      _ = (L.lift g*L.lift h)*(chi g*chi h) := by ac_rfl
      _ = _ := by rw [L.product, ← map_mul, mul_assoc]

theorem twist_preserves_multiplier (L : ProjectiveLine G) (chi : G →* ℝˣ) :
    (twist L chi).multiplier=L.multiplier := rfl

/-- The nonzero real lift factor for a graded cyclic frame. The sign
and scale are inherited from the scalar transformation of the actual
frame; the final factor is an independent braid character. -/
theorem combined_cyclic_frame (r : ℕ) (z w b : ℝ) (hz : z^2=1)
    (E : Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ)
    (O : Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ) :
    ber ((z*Real.exp w) • E) ((z*Real.exp w) • O) * b =
      z^r*Real.exp (w*((r % 2 : ℕ) : ℝ)) * (ber E O*b) := by
  simp only [ber, cyclic_weyl_pin_frame r z w hz]
  ac_rfl

end Multipliers

instance : Inhabited (ArtinRelations (fun _ : Fin 1 => (1 : Multiplicative ℤ))) where
  default :=
    { adjacent := fun i j h => by omega
      remote := fun i j h => by omega }

instance : Inhabited (ProjectiveLine (Multiplicative ℤ)) where
  default :=
    { lift := fun _ => 1
      multiplier := fun _ _ => 1
      product := fun _ _ => rfl }

end InfoGeometry.Canonical.BerezinianBraidCharacter
