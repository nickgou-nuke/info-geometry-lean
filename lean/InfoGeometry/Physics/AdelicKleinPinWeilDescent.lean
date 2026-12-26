/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.AdelicDrazinKuboBerezinian
import InfoGeometry.Physics.KleinPinPolarizedWeilDescent
import InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.AdelicKleinPinWeilDescent

open InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open InfoGeometry.Physics.AdelicDrazinKuboBerezinian
open InfoGeometry.Canonical
open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open InfoGeometry.Physics.KleinPinPolarizedWeilDescent
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open KleinPresentedGroup KleinGlobalBerezinianDescent KleinPinProjectiveLift

variable {X m n : Type*} [MulAction KleinGroup X]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Integral lattice data with genuine invertible left and right changes.
These can come from projective Pin maps; central signs need not be fixed. -/
structure IntegralFamily (X m n : Type*) [MulAction KleinGroup X]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] where
  S : X → Matrix m n ℤ
  L : KleinGroup → X → Matrix m m ℤ
  Li : KleinGroup → X → Matrix m m ℤ
  R : KleinGroup → X → Matrix n n ℤ
  Ri : KleinGroup → X → Matrix n n ℤ
  left_inverse : ∀ g x, Li g x*L g x=1
  right_inverse : ∀ g x, R g x*Ri g x=1
  equivariant : ∀ g x, S (g • x)=L g x*S x*R g x

/-- Concrete integral rank-one family used to anchor the conditional descent
interfaces.  Every field is the identity map, so equivariance is proved by
the matrix identity laws rather than assumed. -/
def unitIntegralFamily : IntegralFamily Unit (Fin 1) (Fin 1) where
  S := fun _ => 1
  L := fun _ _ => 1
  Li := fun _ _ => 1
  R := fun _ _ => 1
  Ri := fun _ _ => 1
  left_inverse := by intro g x; simp
  right_inverse := by intro g x; simp
  equivariant := by intro g x; simp

namespace IntegralFamily
variable (F : IntegralFamily X m n)

theorem ideal_invariant (g : KleinGroup) (x : X) (k : ℕ) :
    determinantalIdeal (F.S (g • x)) k=determinantalIdeal (F.S x) k := by
  rw [F.equivariant,ideal_right_equiv _ _ (F.right_inverse g x),
    ideal_left_equiv _ _ (F.left_inverse g x)]

def descendedIdeal (k : ℕ) : StrictFactor.BaseQuot (X := X) → Ideal ℤ :=
  Quotient.lift (fun x => determinantalIdeal (F.S x) k) (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    rw [← hg,F.ideal_invariant])

def descendedDivisor (k : ℕ) (q : StrictFactor.BaseQuot (X := X)) : ℕ :=
  norm (F.descendedIdeal k q)
def descendedHeight (k : ℕ) (q : StrictFactor.BaseQuot (X := X)) : ℝ :=
  height (F.descendedDivisor k q)
def descendedLoss (k p : ℕ) (q : StrictFactor.BaseQuot (X := X)) : ℕ :=
  localLoss (F.descendedDivisor k q) p

theorem descended_height_primeBudget (k : ℕ) (q : StrictFactor.BaseQuot (X := X)) :
    F.descendedHeight k q=primeBudget (F.descendedDivisor k q) := height_primeBudget _

theorem descended_height_mk (k : ℕ) (x : X) :
    F.descendedHeight k (Quotient.mk _ x)=minorHeight (F.S x) k := rfl

end IntegralFamily

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Keep actual Pin and chiral curvature data and both integral grade
lattices together. The same grade-wise frame maps are explicitly required to be integral.
The right coordinate changes can be independent. No equality with an
actual arithmetic spectral realization is inferred from this. -/
structure GradedIntegralPinFamily (X α β : Type*) [MulAction KleinGroup X]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] where
  pin : PolarizedPinFamily X α β
  evenLattice : IntegralFamily X α α
  oddLattice : IntegralFamily X β β
  evenFrame : ∀ g x, realMatrix (evenLattice.L g x) = (↑(pin.E.U g) : Matrix α α ℝ)
  oddFrame : ∀ g x, realMatrix (oddLattice.L g x) = (↑(pin.O.U g) : Matrix β β ℝ)

/-- Concrete rank-one graded integral Pin family. -/
def jordanGradedIntegralPinFamily : GradedIntegralPinFamily Unit (Fin 1) (Fin 1) where
  pin := jordanPolarizedPinFamily
  evenLattice := unitIntegralFamily
  oddLattice := unitIntegralFamily
  evenFrame := by
    intro g x
    change realMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ) =
      (↑(jordanPolarizedPinFamily.E.U g) : Matrix (Fin 1) (Fin 1) ℝ)
    rw [jordanPolarizedPinFamily_even_U]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [realMatrix]
  oddFrame := by
    intro g x
    change realMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ) =
      (↑(jordanPolarizedPinFamily.O.U g) : Matrix (Fin 1) (Fin 1) ℝ)
    rw [jordanPolarizedPinFamily_odd_U]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [realMatrix]

namespace GradedIntegralPinFamily
variable (F : GradedIntegralPinFamily X α β)

def descendedSignedHeight (q : StrictFactor.BaseQuot (X := X)) : ℝ :=
  F.evenLattice.descendedHeight (Fintype.card α) q -
    F.oddLattice.descendedHeight (Fintype.card β) q

theorem signedHeight_mk (x : X) :
    F.descendedSignedHeight (Quotient.mk _ x) =
      detHeight (F.evenLattice.S x)-detHeight (F.oddLattice.S x) := by
  unfold descendedSignedHeight
  rw [IntegralFamily.descended_height_mk,IntegralFamily.descended_height_mk]
  unfold minorHeight detHeight detIndex
  rw [divisor_top_card,divisor_top_card]

/-- At each representative the descended signed lattice height is
exactly the finite graded log-Gram volume correction. -/
theorem descended_logBer_comparison (x : X)
    (Kp : Matrix α α ℝ) (Km : Matrix β β ℝ)
    (hp : Kp.det≠0) (hm : Km.det≠0)
    (hAp : (F.evenLattice.S x).det≠0) (hAm : (F.oddLattice.S x).det≠0) :
    logBer (gram Kp (realMatrix (F.evenLattice.S x)))
      (gram Km (realMatrix (F.oddLattice.S x))) =
      logBer Kp Km+2*F.descendedSignedHeight (Quotient.mk _ x) := by
  rw [logBer_adelic Kp Km _ _ hp hm hAp hAm,F.signedHeight_mk]
  unfold detHeight
  rw [height_primeBudget,height_primeBudget]

/-- Height descent alone does not trivialize a Pin multiplier. The
existing strict Berezinian descent requires the binary obstruction. -/
def strictFactor
    (hc : indexParity (α := α) (β := β)*
      KleinPinMultiplierComparison.defect F.pin.E.multiplier=0) :
    StrictFactor X := F.pin.strictFactor hc

end GradedIntegralPinFamily

section Relative
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The reflection-odd coordinates are resolved by an integral minor.
The factorization through a coordinate chart is a real linear equality,
so the full synthesis can have a nontrivial kernel elsewhere. -/
theorem minor_relative_faithfulness (T : V →ₗ[ℝ] V)
    (S : V →ₗ[ℝ] (m → ℝ)) (k : ℕ)
    (O : (Fin k → ℝ) →ₗ[ℝ] V)
    (A : Matrix m (Fin k) ℤ) (r : Fin k → m)
    (hA : (A.submatrix r id).det≠0)
    (hcover : ∀ v,∃ w, O w=v-T v)
    (hrealize : ∀ w,S (O w)=(realMatrix A).mulVecLin w) :
    Transverse S T := by
  intro v hv
  obtain ⟨w,hw⟩ := hcover v
  have hz : (realMatrix A).mulVecLin w=0 := by
    rw [← hrealize,hw,hv]
  have hinj := real_synthesis_injective_of_minor k A r hA
  have hw0 : w=0 := hinj (by simpa using hz)
  rw [← hw,hw0,map_zero]

/-- The positive metric may be the BKM pairing on the actual synthesized
observable space. All three native pairing properties are explicit. -/
theorem minor_weil_positive_iff (T : V →ₗ[ℝ] V) (hT : ∀ v,T (T v)=v)
    (S : V →ₗ[ℝ] (m → ℝ)) (k : ℕ)
    (O : (Fin k → ℝ) →ₗ[ℝ] V) (A : Matrix m (Fin k) ℤ) (r : Fin k → m)
    (hA : (A.submatrix r id).det≠0)
    (hcover : ∀ v,∃ w,O w=v-T v)
    (hrealize : ∀ w,S (O w)=(realMatrix A).mulVecLin w)
    (B : (m → ℝ) → (m → ℝ) → ℝ)
    (hzero : B 0 0=0) (hneg : ∀ x y,B x (-y)= -B x y)
    (hpos : ∀ x,x≠0 → 0<B x x) :
    (∀ v,0≤twisted B S T v) ↔ T=LinearMap.id :=
  transverse_twisted_nonneg_iff B hzero hneg hpos S T hT
    (minor_relative_faithfulness T S k O A r hA hcover hrealize)

/-- The diagonal faithful Kubo--Mori eigenframe form, viewed as a
real pairing on modular modes. -/
def modeBKM {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (x y : (ι × ι) → ℝ) : ℝ :=
  ∑ i, InfoGeometry.Canonical.ModularLogarithmicMean.logMean (p i.1) (p i.2)*x i*y i

theorem modeBKM_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (x y : (ι × ι) → ℝ) :
    modeBKM p x y =
      ∑ i,x i*(FaithfulModularDrazin.kuboMatrix p).mulVec y i := by
  unfold modeBKM FaithfulModularDrazin.kuboMatrix
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

theorem modeBKM_zero {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    modeBKM p 0 0=0 := by simp [modeBKM]

theorem modeBKM_neg {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (x y : (ι × ι) → ℝ) : modeBKM p x (-y)= -modeBKM p x y := by
  simp [modeBKM,mul_neg,Finset.sum_neg_distrib]

theorem modeBKM_pos {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (x : (ι × ι) → ℝ) (hx : x ≠ 0) : 0 < modeBKM p x x := by
  classical
  have he : ∃ i, x i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hx (funext hn)
  obtain ⟨i,hi⟩ := he
  have h (j : ι × ι) :
      InfoGeometry.Canonical.ModularLogarithmicMean.logMean (p j.1) (p j.2)*x j*x j =
        InfoGeometry.Canonical.ModularLogarithmicMean.logMean (p j.1) (p j.2)*(x j)^2 := by ring
  unfold modeBKM
  simp_rw [h]
  exact lt_of_lt_of_le
    (mul_pos (InfoGeometry.Canonical.ModularLogarithmicMean.logMean_pos
      (a := p i.1) (hp i.2)) (sq_pos_of_ne_zero hi))
    (Finset.single_le_sum (fun j _ => mul_nonneg
      (InfoGeometry.Canonical.ModularLogarithmicMean.logMean_pos
        (a := p j.1) (hp j.2)).le (sq_nonneg (x j))) (Finset.mem_univ i))

theorem modular_minor_weil_positive_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i,0<p i)
    (T : V →ₗ[ℝ] V) (hT : ∀ v,T (T v)=v)
    (S : V →ₗ[ℝ] ((ι × ι) → ℝ)) (k : ℕ)
    (O : (Fin k → ℝ) →ₗ[ℝ] V) (A : Matrix (ι × ι) (Fin k) ℤ)
    (r : Fin k → ι × ι) (hA : (A.submatrix r id).det≠0)
    (hcover : ∀ v,∃ w,O w=v-T v)
    (hrealize : ∀ w,S (O w)=(realMatrix A).mulVecLin w) :
    (∀ v,0≤twisted (modeBKM p) S T v) ↔ T=LinearMap.id :=
  minor_weil_positive_iff T hT S k O A r hA hcover hrealize
    (modeBKM p) (modeBKM_zero p) (modeBKM_neg p) (modeBKM_pos p hp)

/-- The global Weil inference uses actual odd test realization, not an
assumption that a nonnegative lattice height is Weil positivity. -/
theorem adelic_weil_reflection {I Test : Type*} {W : I → Type*}
    [∀ i,AddCommGroup (W i)] [∀ i,Module ℝ (W i)]
    (T : V →ₗ[ℝ] V) (hT : ∀ v,T (T v)=v)
    (S : ∀ i,V →ₗ[ℝ] W i) (B : ∀ i,W i → W i → ℝ)
    (Weil : Test → ℝ)
    (E : ArithmeticExplicitFormulaNormalization.OddTestRealization T S B Weil)
    (hneg : ∀ i x y,B i x (-y)= -B i x y)
    (hpos : ∀ i x,x≠0 → 0<B i x x)
    (ht : FamilyTransverse S T) (hw : ∀ g,0≤Weil g) :
    T=LinearMap.id :=
  ArithmeticExplicitFormulaNormalization.weil_positivity_implies_reflection_id
    T hT S B Weil E hneg hpos ht hw

/-- A single certified nonzero odd-sector minor at one stage suffices
for joint relative faithfulness. The arithmetic explicit formula is
still an independently supplied test realization. -/
theorem adelic_modular_weil_from_minor {I Test ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (T : V →ₗ[ℝ] V) (hT : ∀ v,T (T v)=v)
    (S : ∀ i : I,V →ₗ[ℝ] ((ι × ι) → ℝ))
    (p : I → ι → ℝ) (hp : ∀ i j,0<p i j)
    (i₀ : I) (k : ℕ) (O : (Fin k → ℝ) →ₗ[ℝ] V)
    (A : Matrix (ι × ι) (Fin k) ℤ) (r : Fin k → ι × ι)
    (hA : (A.submatrix r id).det≠0)
    (hcover : ∀ v,∃ w,O w=v-T v)
    (hrealize : ∀ w,S i₀ (O w)=(realMatrix A).mulVecLin w)
    (Weil : Test → ℝ)
    (E : ArithmeticExplicitFormulaNormalization.OddTestRealization
      T S (fun i => modeBKM (p i)) Weil)
    (hw : ∀ g,0≤Weil g) : T=LinearMap.id := by
  apply adelic_weil_reflection T hT S (fun i => modeBKM (p i)) Weil E
    (fun i => modeBKM_neg (p i)) (fun i => modeBKM_pos (p i) (hp i)) _ hw
  intro v hv
  exact minor_relative_faithfulness T (S i₀) k O A r hA hcover hrealize v (hv i₀)

end Relative
end InfoGeometry.Physics.AdelicKleinPinWeilDescent
