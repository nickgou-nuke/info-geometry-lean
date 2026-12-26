/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.GroupTheory.PresentedGroup
import InfoGeometry.Canonical.BerezinianBraidCharacter

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ArtinSpectralMonodromy
open BerezinianBraidCharacter

/-- n generators, n+1 strands. Native free-group relators, not an
axiomatized braid group. -/
def adjacentRel {n : ℕ} (i j : Fin n) : FreeGroup (Fin n) :=
  (FreeGroup.of i*FreeGroup.of j*FreeGroup.of i) *
    (FreeGroup.of j*FreeGroup.of i*FreeGroup.of j)⁻¹

def remoteRel {n : ℕ} (i j : Fin n) : FreeGroup (Fin n) :=
  (FreeGroup.of i*FreeGroup.of j)*(FreeGroup.of j*FreeGroup.of i)⁻¹

def relators (n : ℕ) : Set (FreeGroup (Fin n)) :=
  {r | (∃ i j : Fin n, j.val=i.val+1 ∧ r=adjacentRel i j) ∨
       (∃ i j : Fin n, i.val+1<j.val ∧ r=remoteRel i j)}

abbrev ArtinGroup (n : ℕ) := PresentedGroup (relators n)

def generator {n : ℕ} (i : Fin n) : ArtinGroup n := PresentedGroup.of i

variable {G : Type*} [Group G]

theorem relators_killed {n : ℕ} (U : Fin n → G) (h : ArtinRelations U) :
    ∀ r ∈ relators n, (FreeGroup.lift U) r=1 := by
  intro r hr
  rcases hr with ⟨i,j,hij,rfl⟩ | ⟨i,j,hij,rfl⟩
  · simp [adjacentRel, h.adjacent i j hij]
  · simp [remoteRel, h.remote i j hij]

/-- Universal extension through the actual group presentation. -/
def representation {n : ℕ} (U : Fin n → G) (h : ArtinRelations U) :
    ArtinGroup n →* G :=
  PresentedGroup.toGroup (relators_killed U h)

@[simp] theorem representation_generator {n : ℕ} (U : Fin n → G)
    (h : ArtinRelations U) (i : Fin n) :
    representation U h (generator i)=U i := by
  simp [representation,generator]

/-- Constant scalar assignment respects every Artin relator. Units carry
the inverse, so negative braid exponents are meaningful. -/
theorem constant_relations {H : Type*} [Group H] {n : ℕ} (d : H) :
    ArtinRelations (fun _ : Fin n => d) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

def scalarRepresentation {H : Type*} [Group H] (n : ℕ) (d : H) :
    ArtinGroup n →* H :=
  representation (fun _ => d) (constant_relations d)

def braidWord {n : ℕ} : Word n → ArtinGroup n := wordValue generator

theorem representation_word {n : ℕ} (U : Fin n → G)
    (h : ArtinRelations U) (w : Word n) :
    representation U h (braidWord w)=wordValue U w := by
  induction w with
  | nil => simp [braidWord,wordValue]
  | cons s w ih =>
    change representation U h (letter generator s*braidWord w)=_
    rw [map_mul,ih]
    rcases s with ⟨i,k⟩
    cases k <;> simp [letter,wordValue]

/-- Writhe now descends to an actual homomorphism on the presented
group, expressed multiplicatively as Multiplicative ℤ. -/
def writheHom (n : ℕ) : ArtinGroup n →* Multiplicative ℤ :=
  scalarRepresentation n (Multiplicative.ofAdd 1)

theorem scalar_word {H : Type*} [CommGroup H] {n : ℕ} (d : H) (w : Word n) :
    scalarRepresentation n d (braidWord w)=d^writhe w := by
  rw [scalarRepresentation,representation_word]
  have hh := word_character (fun _ : Fin n => d) (MonoidHom.id H) d
    (fun _ => rfl) w
  simpa using hh

/-- Consequently no relation-equivalent braid words can have different
writhe. This is a genuine descent statement, not just a numerical test. -/
theorem same_braid_same_writhe {n : ℕ} (u v : Word n)
    (h : braidWord u=braidWord v) : writhe u=writhe v := by
  have he := congrArg (writheHom n) h
  simp only [writheHom,scalar_word] at he
  have hh := congrArg Multiplicative.toAdd he
  simpa using hh

/-- The analytic monodromy group is supplied by the actual spectral
family; the lift into the Artin presentation is an explicit hypothesis. -/
def sheetMonodromy {L I : Type*} [Group L] {n : ℕ}
    (b : L →* ArtinGroup n) (U : Fin n → Equiv.Perm I)
    (h : ArtinRelations U) : L →* Equiv.Perm I :=
  (representation U h).comp b

end InfoGeometry.Canonical.ArtinSpectralMonodromy
