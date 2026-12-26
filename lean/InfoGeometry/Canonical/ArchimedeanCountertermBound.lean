/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ArchimedeanCountertermBound
open scoped BigOperators

/-- Real part of the nth digamma summand at 1/4 + it.
Here t is the imaginary part of the gamma argument (half the
critical-line frequency in the completed Riemann zeta function). -/
def gammaTerm (n : ℕ) (t : ℝ) : ℝ :=
  1/((n:ℝ)+1)-((n:ℝ)+1/4)/(((n:ℝ)+1/4)^2+t^2)

theorem gammaTerm_split (n : ℕ) (t : ℝ) :
    gammaTerm n t =
      t^2/(((n:ℝ)+1/4)*(((n:ℝ)+1/4)^2+t^2)) -
      (3/4)/(((n:ℝ)+1)*((n:ℝ)+1/4)) := by
  unfold gammaTerm
  have hx : 0<(n:ℝ)+1 := by positivity
  have hy : 0<(n:ℝ)+1/4 := by positivity
  have hz : 0<((n:ℝ)+1/4)^2+t^2 := by positivity
  field_simp [hx.ne',hy.ne',hz.ne'] <;> ring

/-- A coarse but uniform envelope, sufficient for a quadratic frequency
budget. No asymptotic estimate for the actual Gamma function is assumed. -/
theorem gammaTerm_abs_bound (n : ℕ) (t : ℝ) :
    |gammaTerm n t| ≤ (3+64*t^2)/((n:ℝ)+1)^2 := by
  let x : ℝ := (n:ℝ)+1
  let y : ℝ := (n:ℝ)+1/4
  have hx : 0<x := by dsimp [x]; positivity
  have hy : 0<y := by dsimp [y]; positivity
  have hx1 : 1≤x := by
    have hn : (0:ℝ)≤n := by positivity
    dsimp [x]
    linarith
  have hxy : x/4≤y := by
    dsimp [x,y]
    have hn : (0:ℝ)≤n := by positivity
    linarith
  have hden1 : x^2/4≤x*y := by
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hxy)]
  have hden2 : (x/4)^3≤y*(y^2+t^2) := by
    calc
      _ ≤ y^3 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hy.le (sq_nonneg t)]
  have ha : (3/4:ℝ)/(x*y)≤3/x^2 := by
    calc
      _ ≤ (3/4:ℝ)/(x^2/4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden1
      _ = _ := by field_simp [hx.ne'] <;> ring
  have hb : t^2/(y*(y^2+t^2))≤64*t^2/x^2 := by
    calc
      _ ≤ t^2/(x/4)^3 :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hden2
      _ = 64*t^2/x^3 := by field_simp [hx.ne'] <;> ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)]
  have ha0 : 0≤(3/4:ℝ)/(x*y) := by positivity
  have hb0 : 0≤t^2/(y*(y^2+t^2)) := by positivity
  rw [gammaTerm_split]
  change |t^2/(y*(y^2+t^2))-(3/4)/(x*y)| ≤ (3+64*t^2)/x^2
  rw [add_div]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Comparison with a telescoping majorant; a finite bound independent
of the number of gamma summands. -/
theorem reciprocal_square_step (n : ℕ) :
    1/((n:ℝ)+1)^2 ≤ 2*(1/((n:ℝ)+1)-1/((n:ℝ)+2)) := by
  let x : ℝ := (n:ℝ)+1
  have hx : 0<x := by dsimp [x]; positivity
  have hx1 : 1≤x := by
    have hn : (0:ℝ)≤n := by positivity
    dsimp [x]
    linarith
  have hx2 : 0<x+1 := by positivity
  have he : (n:ℝ)+2=x+1 := by dsimp [x]; ring
  rw [he]
  change 1/x^2 ≤ 2*(1/x-1/(x+1))
  calc
    _ ≤ 2/(x*(x+1)) := by
      apply (le_div_iff₀ (mul_pos hx hx2)).2
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0<x^2)).2
      nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
    _ = _ := by field_simp [hx.ne',hx2.ne'] <;> ring

theorem reciprocal_square_sum (N : ℕ) :
    (∑ n∈Finset.range N,1/((n:ℝ)+1)^2) ≤ 2*(1-1/((N:ℝ)+1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have h := reciprocal_square_step N
    have he : (N:ℝ)+1+1=(N:ℝ)+2 := by ring
    rw [he]
    linarith

theorem reciprocal_square_sum_le_two (N : ℕ) :
    (∑ n∈Finset.range N,1/((n:ℝ)+1)^2)≤2 := by
  have h := reciprocal_square_sum N
  have hn : 0≤1/((N:ℝ)+1) := by positivity
  linarith

def partialSymbol (c : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  c+∑ n∈Finset.range N,gammaTerm n t

theorem gamma_sum_abs (N : ℕ) (t : ℝ) :
    |∑ n∈Finset.range N,gammaTerm n t| ≤
      ∑ n∈Finset.range N,|gammaTerm n t| := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith [abs_add_le (∑ n∈Finset.range N,gammaTerm n t) (gammaTerm N t)]

theorem partialSymbol_bound (c : ℝ) (N : ℕ) (t : ℝ) :
    |partialSymbol c N t| ≤ |c|+6+128*t^2 := by
  have hsum : (∑ n∈Finset.range N,|gammaTerm n t|) ≤
      (3+64*t^2)*(∑ n∈Finset.range N,1/((n:ℝ)+1)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    simpa [div_eq_mul_inv] using gammaTerm_abs_bound n t
  have hprod := mul_le_mul_of_nonneg_left (reciprocal_square_sum_le_two N)
    (show 0≤3+64*t^2 by positivity)
  have h := abs_add_le c (∑ n∈Finset.range N,gammaTerm n t)
  have hgam := gamma_sum_abs N t
  unfold partialSymbol
  linarith

/-- Every pointwise limit of the truncated symbols inherits the uniform
envelope. The analytic identification with digamma is a separate input. -/
theorem limitSymbol_bound (c t s : ℝ)
    (h : Filter.Tendsto (fun N => partialSymbol c N t) Filter.atTop (nhds s)) :
    |s|≤|c|+6+128*t^2 := by
  have hclosed : IsClosed {x : ℝ | |x|≤|c|+6+128*t^2} :=
    isClosed_le continuous_abs continuous_const
  exact hclosed.mem_of_tendsto h (Filter.Eventually.of_forall (fun N => partialSymbol_bound c N t))

section Quadrature
variable {J : Type*} [Fintype J]

/-- Finite positive quadrature of the spectral archimedean response. -/
def archCost (a t : J → ℝ) (f : J → ℂ) : ℝ :=
  ∑ j,a j*(1+(t j)^2)*‖f j‖^2

def archResponse (a s : J → ℝ) (f : J → ℂ) : ℝ :=
  ∑ j,a j*s j*‖f j‖^2

theorem archCost_nonnegative (a t : J → ℝ) (ha : ∀ j,0≤a j) (f : J → ℂ) :
    0≤archCost a t f := by
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (ha j) (by positivity)) (sq_nonneg _)

theorem archResponse_upper (a t s : J → ℝ) (ha : ∀ j,0≤a j)
    (C : ℝ) (h : ∀ j,s j≤C*(1+(t j)^2)) (f : J → ℂ) :
    archResponse a s f≤C*archCost a t f := by
  unfold archResponse archCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ (a j*(C*(1+(t j)^2)))*‖f j‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h j) (ha j)) (sq_nonneg _)
    _ = _ := by ring

/-- For partial digamma symbols this budget uses an explicit uniform
constant, rather than a hypothesized small correction. -/
theorem partial_arch_upper (a t : J → ℝ) (ha : ∀ j,0≤a j)
    (c : ℝ) (N : ℕ) (f : J → ℂ) :
    archResponse a (fun j => partialSymbol c N (t j)) f≤
      (|c|+134)*archCost a t f := by
  apply archResponse_upper a t _ ha
  intro j
  have h := partialSymbol_bound c N (t j)
  have he := le_abs_self (partialSymbol c N (t j))
  nlinarith [mul_nonneg (abs_nonneg c) (sq_nonneg (t j)),sq_nonneg (t j)]

/-- The same envelope applies to any convergent symbol represented by
the partial sums. -/
theorem limit_arch_upper (a t s : J → ℝ) (ha : ∀ j,0≤a j)
    (c : ℝ) (hs : ∀ j,Filter.Tendsto (fun N => partialSymbol c N (t j))
      Filter.atTop (nhds (s j))) (f : J → ℂ) :
    archResponse a s f≤(|c|+134)*archCost a t f := by
  apply archResponse_upper a t s ha
  intro j
  have h := limitSymbol_bound c (t j) (s j) (hs j)
  have he := le_abs_self (s j)
  nlinarith [mul_nonneg (abs_nonneg c) (sq_nonneg (t j)),sq_nonneg (t j)]

/-- A polynomial in translations acts by unit phases on the critical
line. The l1 size of its coefficients bounds its multiplier. -/
theorem unit_phase_norm_bound {K : Type*} [Fintype K]
    (c z : K → ℂ) (hz : ∀ i,‖z i‖=1) :
    ‖∑ i,c i*z i‖≤∑ i,‖c i‖ := by
  calc
    _ ≤ ∑ i,‖c i*z i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_mul,hz]

/-- A coefficient budget for the translated test's finite archimedean
quadrature. This exposes the conditioning cost of localization. -/
theorem translated_arch_cost {K : Type*} [Fintype K]
    (a t : J → ℝ) (ha : ∀ j,0≤a j) (b : J → ℂ)
    (c : K → ℂ) (z : J → K → ℂ) (hz : ∀ j i,‖z j i‖=1) :
    archCost a t (fun j => b j*(∑ i,c i*z j i))≤
      (∑ i,‖c i‖)^2*archCost a t b := by
  unfold archCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hb := unit_phase_norm_bound c (z j) (hz j)
  have hn : 0≤(∑ i,‖c i‖) := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsq : ‖∑ i,c i*z j i‖^2≤(∑ i,‖c i‖)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb)
      (add_nonneg hn (norm_nonneg (∑ i,c i*z j i)))]
  simp only [norm_mul,mul_pow]
  calc
    _ ≤ (a j*(1+(t j)^2))*(‖b j‖^2*(∑ i,‖c i‖)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
        (mul_nonneg (ha j) (by positivity))
    _ = _ := by ring

/-- A fixed nonzero interpolation value cannot have arbitrarily small
cost if the evaluation is bounded in that cost. -/
theorem localization_cost_floor {A : Type*} (cost : A → ℝ) (ev : A → ℂ)
    (K : ℝ) (hK : 0<K) (hbound : ∀ g,‖ev g‖^2≤K*cost g)
    (g : A) (v : ℂ) (hv : ev g=v) :
    ‖v‖^2/K≤cost g := by
  apply (div_le_iff₀ hK).2
  have h := hbound g
  rw [hv] at h
  linarith

end Quadrature
end InfoGeometry.Canonical.ArchimedeanCountertermBound
end
