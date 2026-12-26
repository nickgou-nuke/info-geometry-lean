/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MellinCartanKreinPrefix
import InfoGeometry.Canonical.ConfluentMellinFunctionalCalculus
import InfoGeometry.Physics.MellinPrimeJetSynthesis

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.MellinCartanKreinCurvature
open Matrix DrazinPeirceSpectralResolvent EquivariantCartanKreinChernWeil SouriauMaurerCartanQuantization
open ConfluentMellinFunctionalCalculus ConfluentSpectralFunctional
open MellinCartanKreinPrefix PrimeMellinSeparation
open KleinPresentedGroup KleinGlobalBerezinianDescent
open ModularCartanKreinMetric FaithfulModularDrazin
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "RM" => Matrix n n ℝ
local notation "CM" => Matrix n n ℂ

/-- Arithmetic scalar extension of the real operator carrier. -/
def complexify (X : RM) : CM := fun i j => (X i j : ℂ)

omit [Fintype n] [DecidableEq n] in
theorem complexify_zero : complexify (0 : RM)=0 := by
  ext i j; simp [complexify]

omit [Fintype n] in
theorem complexify_one : complexify (1 : RM)=1 := by
  ext i j
  by_cases h : i=j <;> simp [complexify,Matrix.one_apply,h]

omit [DecidableEq n] in
theorem complexify_mul (X Y : RM) :
    complexify (X*Y)=complexify X*complexify Y := by
  ext i j
  simp [complexify,Matrix.mul_apply]

theorem complexify_pow (X : RM) (j : ℕ) :
    complexify (X^j)=complexify X^j := by
  induction j with
  | zero => simp [complexify_one]
  | succ j ih => rw [pow_succ,complexify_mul,ih,pow_succ]

omit [Fintype n] [DecidableEq n] in
theorem complexify_zero_iff (X : RM) : complexify X=0 ↔ X=0 := by
  constructor
  · intro h
    ext i j
    have hh := congrArg (fun M : CM => (M i j).re) h
    simpa [complexify] using hh
  · rintro rfl
    exact complexify_zero

theorem real_seed_readout (w : n → ℝ) (X : RM) :
    readoutGram w (complexify X) (complexify X)=kreinGram w X X := by
  have hr : MellinCartanKreinPrefix.realPart (complexify X)=X := by
    ext i j; simp [MellinCartanKreinPrefix.realPart,complexify]
  have hi : imagPart (complexify X)=0 := by ext i j; simp [imagPart,complexify]
  rw [readoutGram,hr,hi,ModularCartanKreinMetric.gram_zero,add_zero]

/-- Pull the terminal radical projector into the left cyclic seed. -/
theorem feature_is_cyclic (Q N W Γ A B : RM) (h : Commute Q N) (j : ℕ) :
    feature Q N W Γ A B j=feature Q N W Γ A B 0*N^j := by
  unfold feature
  rw [pow_zero,mul_one]
  have he := (h.pow_right j).eq
  calc
    _ = (Γ*W*compressedCurvature Q A B)*(N^j*Q) := by noncomm_ring
    _ = (Γ*W*compressedCurvature Q A B)*(Q*N^j) := by rw [he]
    _ = _ := by noncomm_ring

variable {X I : Type*} [MulAction KleinGroup X] [Fintype I]

def seed (E : PolarizedFamily X n) (x : X) : CM :=
  complexify (E.observable 0 x)

def radical (E : PolarizedFamily X n) (x : X) : CM :=
  complexify (E.F.G x*(E.F.D x).radical)

theorem observable_cyclic (E : PolarizedFamily X n) (x : X) (j : ℕ) :
    complexify (E.observable j x)=seed E x*radical E x^j := by
  unfold seed radical
  rw [←complexify_pow,←complexify_mul]
  apply congrArg complexify
  unfold PolarizedFamily.observable
  apply feature_is_cyclic
  exact (E.F.D x).radical_commutes.symm.mul_right (Commute.refl _)

theorem seed_power_zero (E : PolarizedFamily X n) (x : X) :
    seed E x*radical E x^((E.F.D x).index+1)=0 := by
  rw [←observable_cyclic]
  unfold PolarizedFamily.observable
  rw [feature_truncation _ _ _ _ _ (E.F.D x) _ le_rfl,complexify_zero]

theorem exists_observable_order (E : PolarizedFamily X n) (x : X) :
    ∃ r≤(E.F.D x).index+1,DrazinCyclicModule.ExactOrder (seed E x) (radical E x) r :=
  DrazinCyclicModule.exactOrder_exists _ _ _ (seed_power_zero E x)

theorem seed_energy_iff (E : PolarizedFamily X n) (x : X) :
    seed E x=0 ↔ E.descendedEnergy 0 (Quotient.mk _ x)=0 := by
  change complexify (E.observable 0 x)=0 ↔ E.energy 0 x=0
  rw [complexify_zero_iff,E.energy_zero_iff]

/-- An arithmetic packet built from the actual chiral Peirce features,
not arbitrary scalar weights or supertrace moments. -/
def curvaturePacket (E : PolarizedFamily X n) (x : I → X)
    (p : ℕ) (hp : p.Prime) (ρ : I → ℂ)
    (hsep : Function.Injective (fun i => node p (ρ i)))
    (r : I → ℕ)
    (hr : ∀ i,DrazinCyclicModule.ExactOrder (seed E (x i)) (radical E (x i)) (r i)) :
    Packet ℂ CM I :=
  mellinPacket p hp ρ hsep (fun i => seed E (x i)) (fun i => radical E (x i))
    (fun i => (E.F.D (x i)).index+1) r hr

theorem curvaturePacket_length (E : PolarizedFamily X n) (x : I → X)
    (p : ℕ) (hp : p.Prime) (ρ : I → ℂ)
    (hsep : Function.Injective (fun i => node p (ρ i)))
    (r : I → ℕ)
    (hr : ∀ i,DrazinCyclicModule.ExactOrder (seed E (x i)) (radical E (x i)) (r i)) :
    (curvaturePacket E x p hp ρ hsep r hr).length=∑ i,r i := rfl

theorem exists_curvature_prime (_E : PolarizedFamily X n) (_x : I → X)
    (ρ : I → ℂ) (hρ : Function.Injective ρ) (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L≤p ∧ Function.Injective (fun i => node p (ρ i)) := by
  obtain ⟨p,hL,hp,hs⟩ := exists_separating_prime ρ hρ L
  exact ⟨p,hp,hL,hs⟩

/-- Actual positive monomial samples of the confluent spectral packet. -/
theorem sample_power_expansion (F : Packet ℂ CM I) (m : Fin F.length) (v : I → ℂ) :
    ConfluentHankelGeometry.sample F m v =
      ∑ i,v i • (F.seed i*(algebraMap ℂ CM (F.node i)+F.radical i)^(m.val+1)) := by
  simp [ConfluentHankelGeometry.sample,Packet.block,localResponse,
    DrazinCyclicModule.synthesis_apply,map_pow,Polynomial.aeval_X]

/-- The arithmetic Taylor coefficient at a single log-prime-power atom.
The explicit-formula test realization still has to combine these atoms
with the reflected, archimedean and pole terms. -/
def primePowerCoefficient (p m j : ℕ) (z : ℂ) : ℂ :=
  InfoGeometry.Physics.MellinPrimeJetSynthesis.exponentialCoefficient z
    ((m : ℝ)*Real.log (p : ℝ)) j

theorem primePowerCoefficient_zero (p m : ℕ) (z : ℂ) :
    primePowerCoefficient p m 0 z=
      InfoGeometry.Physics.MellinPrimeJetSynthesis.exponentialKernel z
        ((m : ℝ)*Real.log (p : ℝ)) :=
  InfoGeometry.Physics.MellinPrimeJetSynthesis.coefficient_zero _ _

/-- On a square-zero block only the first Mellin derivative survives. -/
theorem squareZero_mellin_radical (p : ℕ) (z : ℂ) (N : CM) (k : ℕ)
    (hN : N*N=0) :
    mellinRadical p z N k =
      N*algebraMap ℂ CM (node p z*(Real.log (p : ℝ) : ℂ)) := by
  unfold mellinRadical reparam
  rw [mul_add,←mul_assoc,hN,zero_mul,add_zero]

/-- The finite Weil implication uses the nonzero descended operator
energies to discharge its relative observability hypothesis. -/
theorem curvature_weil_critical_line {Test : Type*}
    (E : PolarizedFamily X n) (x : I → X)
    (p : ℕ) (hp : p.Prime) (ρ : I → ℂ)
    (hsep : Function.Injective (fun i => node p (ρ i)))
    (r : I → ℕ)
    (hr : ∀ i,DrazinCyclicModule.ExactOrder (seed E (x i)) (radical E (x i)) (r i))
    (w : n → ℝ) (hw : ∀ i,0<w i)
    (σ : I → I) (hs : Function.Involutive σ)
    (hρ : ∀ i,ρ (σ i)=1-star (ρ i))
    (hv : ∀ i,σ i≠i→
      E.descendedEnergy 0 (Quotient.mk _ (x i))≠0 ∨
      E.descendedEnergy 0 (Quotient.mk _ (x (σ i)))≠0)
    (Weil : Test → ℝ)
    (R : PrefixRealization (curvaturePacket E x p hp ρ hsep r hr) w σ Weil)
    (hWeil : ∀ g,0≤Weil g) : ∀ i,(ρ i).re=1/2 := by
  apply prefix_critical_line (curvaturePacket E x p hp ρ hsep r hr) w hw σ hs ρ hρ
    (fun i => node_ne_zero p (ρ i)) _ Weil R hWeil
  intro i hi
  change seed E (x i)≠0 ∨ seed E (x (σ i))≠0
  rcases hv i hi with h | h
  · exact Or.inl (fun hz => h ((seed_energy_iff E (x i)).mp hz))
  · exact Or.inr (fun hz => h ((seed_energy_iff E (x (σ i))).mp hz))

end InfoGeometry.Canonical.MellinCartanKreinCurvature
end
