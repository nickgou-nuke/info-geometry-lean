/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArtinSpectralMonodromy
import InfoGeometry.Canonical.DeterminantPeirceConnection

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.BerezinianHolonomyTransport
open ArtinSpectralMonodromy BerezinianBraidCharacter
open DeterminantPeirceConnection SynthesisProjectorCurvature
open ProjectorChernWeilBianchi

/-- Scalar solution for a real connection coefficient with a given
primitive. This is actual analytic parallel transport, not a phase label. -/
def lineTransport (A : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (A s-A t)

theorem lineTransport_pos (A : ℝ → ℝ) (s t : ℝ) :
    0 < lineTransport A s t := Real.exp_pos _

theorem lineTransport_self (A : ℝ → ℝ) (s : ℝ) :
    lineTransport A s s=1 := by simp [lineTransport]

theorem lineTransport_comp (A : ℝ → ℝ) (s t u : ℝ) :
    lineTransport A t u*lineTransport A s t=lineTransport A s u := by
  unfold lineTransport
  rw [← Real.exp_add]
  congr 1
  ring

theorem lineTransport_reverse (A : ℝ → ℝ) (s t : ℝ) :
    lineTransport A t s=(lineTransport A s t)⁻¹ := by
  unfold lineTransport
  rw [← Real.exp_neg]
  congr 1
  ring

theorem lineTransport_ode (A : ℝ → ℝ) (s t a : ℝ) (h : HasDerivAt A a t) :
    HasDerivAt (lineTransport A s) (-a*lineTransport A s t) t := by
  have hh := ((hasDerivAt_const t (A s)).sub h).exp
  change HasDerivAt (fun x => Real.exp (A s - A x)) (-a * Real.exp (A s - A t)) t
  simpa [zero_sub, mul_comm, neg_mul] using hh

/-- A frame change by exp(b) changes the endpoint factors of parallel
transport, not closed-loop holonomy. -/
theorem lineTransport_gauge (A b : ℝ → ℝ) (s t : ℝ) :
    lineTransport (fun x => A x+b x) s t =
      Real.exp (b s-b t)*lineTransport A s t := by
  unfold lineTransport
  rw [← Real.exp_add]
  congr 1
  ring

theorem lineTransport_periodic_gauge (A b : ℝ → ℝ) (s t : ℝ)
    (h : b s=b t) : lineTransport (fun x => A x+b x) s t=lineTransport A s t := by
  rw [lineTransport_gauge,h,sub_self,Real.exp_zero,one_mul]

section FlatMonodromy
variable {L a b : Type*} [Group L]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Compatibility between actual flat holonomy, a braid lift of loop
classes, and the Artin action on the parity-preserving frame. No
homotopy representation is asserted for an arbitrary curved connection. -/
structure FlatRealization (L a b : Type*) [Group L]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (n : ℕ) where
  braid : L →* ArtinGroup n
  generatorLift : Fin n → ((Matrix a a ℝ)ˣ × (Matrix b b ℝ)ˣ)
  relations : ArtinRelations generatorLift
  holonomy : L →* ((Matrix a a ℝ)ˣ × (Matrix b b ℝ)ˣ)
  compatibility : ∀ l, holonomy l=representation generatorLift relations (braid l)

/-- Concrete trivial flat realization on the empty matrix fibers. -/
def emptyFlatRealization : FlatRealization Unit (Fin 0) (Fin 0) 0 where
  braid :=
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := by intro x y; simp }
  generatorLift := fun i => Fin.elim0 i
  relations :=
    { adjacent := by intro i; exact Fin.elim0 i
      remote := by intro i; exact Fin.elim0 i }
  holonomy :=
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := by intro x y; simp }
  compatibility := by intro l; apply Subsingleton.elim

def lineHolonomy {n : ℕ} (H : FlatRealization L a b n) : L →* ℝˣ :=
  berezinianUnits.comp H.holonomy

theorem lineHolonomy_reverse {n : ℕ} (H : FlatRealization L a b n) (l : L) :
    lineHolonomy H l⁻¹=(lineHolonomy H l)⁻¹ := map_inv _ _

theorem lineHolonomy_conjugacy {n : ℕ} (H : FlatRealization L a b n) (g l : L) :
    lineHolonomy H (g*l*g⁻¹)=lineHolonomy H l := by
  simp only [map_mul,map_inv]
  rw [mul_comm (lineHolonomy H g),mul_assoc,mul_inv_cancel,mul_one]

/-- Holonomy of an actual represented loop, evaluated from a certified
Artin word for its braid. -/
theorem flat_holonomy_writhe {n : ℕ} (H : FlatRealization L a b (n+1))
    (l : L) (w : Word (n+1)) (hw : H.braid l=braidWord w) :
    lineHolonomy H l=(berezinianUnits (H.generatorLift 0))^writhe w := by
  change berezinianUnits (H.holonomy l)=_
  rw [H.compatibility,hw,representation_word]
  exact graded_artin_writhe H.generatorLift H.relations w

/-- If a reversing symmetry conjugates the line holonomy to itself
while sending a loop to its inverse, the real line character is binary. -/
theorem reversing_loop_binary {n : ℕ} (H : FlatRealization L a b n)
    (l g : L) (h : g*l*g⁻¹=l⁻¹) : (lineHolonomy H l)^2=1 := by
  have he := lineHolonomy_conjugacy H g l
  rw [h,lineHolonomy_reverse] at he
  calc
    _ = lineHolonomy H l*lineHolonomy H l := pow_two _
    _ = lineHolonomy H l*(lineHolonomy H l)⁻¹ := by rw [he]
    _ = 1 := mul_inv_cancel _

end FlatMonodromy
end InfoGeometry.Canonical.BerezinianHolonomyTransport
