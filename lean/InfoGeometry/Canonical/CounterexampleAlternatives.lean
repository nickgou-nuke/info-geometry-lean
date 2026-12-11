/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
set_option autoImplicit false

/-!
# Canonical alternatives to counterexample-driven claims

The repository contains many finite witnesses showing that a stronger slogan
is false.  This owner file records general algebraic replacements.  The
statements use arbitrary associative rings or additive groups, rather than
scalar diagonal models.
-/

namespace InfoGeometry.Canonical.CounterexampleAlternatives

variable {A B : Type*}

theorem positive_entry_ne_zero_entry
    [Preorder A] [Zero A] (P Q : A) (hP : 0 < P) (hQ : Q = 0) : P ≠ Q := by
  intro h
  exact (ne_of_gt hP) (hQ ▸ h)

theorem nonzero_nonnegative_not_le_zero
    [PartialOrder A] [Zero A] (x : A) (hx : 0 ≤ x) (hne : x ≠ 0) :
    ¬ x ≤ 0 := by
  intro h
  exact hne (le_antisymm h hx)

theorem positive_normalization_sum_not_additive
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x y a b : K} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    (x + y) / (a + b) ≠ x / a + y / b := by
  intro h
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  field_simp [hab, ha0, hb0] at h
  have hpos : 0 < x * b ^ 2 + y * a ^ 2 :=
    add_pos (mul_pos hx (sq_pos_of_pos hb)) (mul_pos hy (sq_pos_of_pos ha))
  linarith

theorem common_scaling_division_invariant
    {K : Type*} [Field K] (c w total : K) (hc : c ≠ 0) :
    (c * w) / (c * total) = w / total := by
  rw [mul_div_mul_left w total hc]

theorem nonnegative_finite_sum_eq_zero_iff
    {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type*} [Fintype ι] (f : ι → K) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i = 0) ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    have hz : f = 0 := (Fintype.sum_eq_zero_iff_of_nonneg hf).mp h
    exact congrFun hz i
  · intro h
    simp [h]

theorem star_symmetric_sum_of_self_adjoint
    [Ring A] [StarRing A] (x y : A)
    (hx : star x = x) (hy : star y = y) :
    star (x + y) = x + y := by
  rw [star_add, hx, hy]

theorem self_adjoint_unitary_is_involution
    [Ring A] [StarRing A] (u : A)
    (hstar : star u = u) (hunit : star u * u = 1) : u * u = 1 := by
  simpa [hstar] using hunit

theorem complement_idempotent_of_idempotent
    [Ring A] (e : A) (he : e * e = e) :
    (1 - e) * (1 - e) = 1 - e ∧ e * (1 - e) = 0 ∧ (1 - e) * e = 0 := by
  constructor
  · calc
      (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [he]; abel
  · constructor
    · rw [mul_sub, mul_one, he, sub_self]
    · rw [sub_mul, one_mul, he, sub_self]

theorem nonzero_idempotent_not_square_zero
    [MonoidWithZero A] (e : A) (he : e * e = e) (hne : e ≠ 0) :
    e * e ≠ 0 := by
  rw [he]
  exact hne

theorem proper_idempotent_not_unit
    [MonoidWithZero A] [Nontrivial A] {e : A}
    (he : e * e = e) (hproper : e ≠ 1) :
    ¬ IsUnit e := by
  intro hue
  rcases hue with ⟨u, rfl⟩
  apply hproper
  have hleft := congrArg (fun z : A => (↑u⁻¹ : A) * z) he
  simpa [mul_assoc] using hleft

theorem nonzero_square_zero_not_unit
    [MonoidWithZero A] [Nontrivial A] {x : A}
    (hx : x * x = 0) (hx0 : x ≠ 0) :
    ¬ IsUnit x := by
  intro hunit
  rcases hunit with ⟨u, hu⟩
  have hleft : (↑u⁻¹ : A) * (x * x) = (↑u⁻¹ : A) * 0 := by
    rw [hx]
  have hcancel : x = 0 := by
    rw [← hu] at hleft
    simpa [mul_assoc] using hleft
  exact hx0 hcancel

theorem orthogonal_idempotent_sum_idempotent
    [Ring A] (e f : A) (he : e * e = e) (hf : f * f = f)
    (hef : e * f = 0) (hfe : f * e = 0) :
    (e + f) * (e + f) = e + f := by
  calc
    (e + f) * (e + f) = e * e + e * f + (f * e + f * f) := by noncomm_ring
    _ = e + f := by rw [he, hef, hfe, hf]; abel

theorem orthogonal_idempotents_have_zero_jordan_product
    [Ring A] (e f : A) (hef : e * f = 0) (hfe : f * e = 0) :
    e * f + f * e = 0 := by
  rw [hef, hfe, add_zero]

theorem star_sandwich_of_self_adjoint
    [Ring A] [StarRing A] (e x : A) (he : star e = e) :
    star (e * x * e) = e * star x * e := by
  rw [star_mul, star_mul, he]
  simp only [mul_assoc]

theorem peirce_corner_square_zero
    [Semiring A] (p q x : A) (hqp : q * p = 0) :
    (p * x * q) * (p * x * q) = 0 := by
  calc
    (p * x * q) * (p * x * q) = p * x * (q * p) * x * q := by
      simp only [mul_assoc]
    _ = 0 := by rw [hqp, mul_zero, zero_mul, zero_mul]

theorem mismatched_peirce_product_zero
    [Semiring A] (p q r s x y : A) (hqr : q * r = 0) :
    (p * x * q) * (r * y * s) = 0 := by
  calc
    (p * x * q) * (r * y * s) = p * x * (q * r) * y * s := by
      simp only [mul_assoc]
    _ = 0 := by rw [hqr, mul_zero, zero_mul, zero_mul]

theorem peirce_corner_absorption
    [Semigroup A] (p q x : A) (hp : p * p = p) (hq : q * q = q) :
    p * (p * x * q) = p * x * q ∧
      (p * x * q) * q = p * x * q := by
  constructor
  · calc
      p * (p * x * q) = (p * p) * x * q := by simp only [mul_assoc]
      _ = p * x * q := by rw [hp]
  · calc
      (p * x * q) * q = p * x * (q * q) := by simp only [mul_assoc]
      _ = p * x * q := by rw [hq]

theorem finite_peirce_reconstruction
    [Semiring A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → A) (hcomplete : ∑ i, p i = 1) (x : A) :
    (∑ i, ∑ j, p i * x * p j) = x := by
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  rw [hcomplete, one_mul, mul_one]

theorem ring_hom_preserves_associator
    [Ring A] [Ring B]
    (f : A →+* B) (x y z : A) :
    f ((x * y) * z - x * (y * z)) =
      (f x * f y) * f z - f x * (f y * f z) := by
  simp only [map_sub, map_mul]

theorem ring_hom_preserves_idempotent
    [Semiring A] [Semiring B] (f : A →+* B) (e : A)
    (he : e * e = e) : f e * f e = f e := by
  rw [← f.map_mul, he]

theorem ring_hom_preserves_orthogonal_pair
    [Semiring A] [Semiring B] (f : A →+* B) (e g : A)
    (heg : e * g = 0) (hge : g * e = 0) :
    f e * f g = 0 ∧ f g * f e = 0 := by
  constructor
  · rw [← f.map_mul, heg, map_zero]
  · rw [← f.map_mul, hge, map_zero]

theorem ring_hom_preserves_peirce_corner
    [Semiring A] [Semiring B] (f : A →+* B) (p q x : A) :
    f (p * x * q) = f p * f x * f q := by
  simp only [map_mul]

theorem ring_hom_supported_element_zero
    [Semiring A] [Semiring B] (f : A →+* B) (s x : A)
    (hsx : s * x = x) (hs : f s = 0) :
    f x = 0 := by
  calc
    f x = f (s * x) := by rw [hsx]
    _ = f s * f x := f.map_mul s x
    _ = 0 := by rw [hs, zero_mul]

theorem injective_multiplicative_map_forces_associative
    {C D : Type*} [Mul C] [Semigroup D]
    (f : C → D) (hmul : ∀ x y, f (x * y) = f x * f y)
    (hinj : Function.Injective f) :
    ∀ x y z : C, (x * y) * z = x * (y * z) := by
  intro x y z
  apply hinj
  calc
    f ((x * y) * z) = (f x * f y) * f z := by
      rw [hmul, hmul]
    _ = f x * (f y * f z) := mul_assoc _ _ _
    _ = f (x * (y * z)) := by
      rw [hmul, hmul]

theorem no_injective_multiplicative_map_of_nonassociative
    {C D : Type*} [Mul C] [Semigroup D]
    (hassoc : ∃ x y z : C, (x * y) * z ≠ x * (y * z)) :
    ¬ ∃ f : C → D, (∀ x y, f (x * y) = f x * f y) ∧ Function.Injective f := by
  rintro ⟨f, hmul, hinj⟩
  rcases hassoc with ⟨x, y, z, hxyz⟩
  exact hxyz (injective_multiplicative_map_forces_associative f hmul hinj x y z)

theorem cyclic_additive_readout_vanishes_of_split_identity
    {C K ι : Type*} [Monoid C] [AddCommMonoid C] [AddCommMonoid K]
    [Fintype ι] (τ : C →+ K) (s t : ι → C)
    (hpartition : (∑ i, s i * t i) = 1)
    (hzero : ∀ i, t i * s i = 0)
    (hcyclic : ∀ x y, τ (x * y) = τ (y * x)) :
    τ 1 = 0 := by
  calc
    τ 1 = τ (∑ i, s i * t i) := by rw [hpartition]
    _ = ∑ i, τ (s i * t i) := by
      exact map_sum τ (fun i => s i * t i) Finset.univ
    _ = ∑ i, τ (t i * s i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hcyclic _ _
    _ = 0 := by simp [hzero]

theorem no_normalized_cyclic_additive_readout_of_split_identity
    {C K ι : Type*} [Monoid C] [AddCommMonoid C] [Ring K] [Nontrivial K]
    [Fintype ι] (s t : ι → C)
    (hpartition : (∑ i, s i * t i) = 1)
    (hzero : ∀ i, t i * s i = 0) :
    ¬ ∃ τ : C →+ K, τ 1 = 1 ∧ ∀ x y, τ (x * y) = τ (y * x) := by
  rintro ⟨τ, hnorm, hcyclic⟩
  have hvanish := cyclic_additive_readout_vanishes_of_split_identity τ s t
    hpartition hzero hcyclic
  rw [hnorm] at hvanish
  exact one_ne_zero hvanish

theorem cycle_sum_zero_of_potential
    [AddCommGroup A] (u v w : A) :
    ((v - u) + (w - v) + (u - w)) = 0 := by
  abel

theorem mp_range_idempotent
    [Semiring A] (x m : A) (hxm : x * m * x = x) :
    (x * m) * (x * m) = x * m := by
  calc
    (x * m) * (x * m) = (x * m * x) * m := by simp only [mul_assoc]
    _ = x * m := by rw [hxm]

theorem idempotent_additive_readout_not_multiplicative
    {C K : Type*} [Semiring C] [Ring K] [NoZeroDivisors K]
    (φ : C →+ K) (e : C) (he : e * e = e)
    (hzero : φ e ≠ 0) (hone : φ e ≠ 1) :
    φ (e * e) ≠ φ e * φ e := by
  intro h
  have hfixed : φ e = φ e * φ e := by
    simpa [he] using h
  have hfactor : φ e * (1 - φ e) = 0 := by
    calc
      φ e * (1 - φ e) = φ e - φ e * φ e := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hfixed
  rcases mul_eq_zero.mp hfactor with hzero' | hone'
  · exact hzero hzero'
  · apply hone
    exact (sub_eq_zero.mp hone').symm

theorem matrix_commutator_trace_zero
    {K : Type*} [CommRing K]
    {n : Type*} [Fintype n] [DecidableEq n]
    (a b : Matrix n n K) :
    Matrix.trace (a * b - b * a) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem square_zero_endomorphism_has_strict_kernel
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Module.End R M) (hN : N * N = 0) (hN0 : N ≠ 0) :
    LinearMap.ker N ≤ LinearMap.ker (N * N) ∧
      LinearMap.ker N ≠ LinearMap.ker (N * N) := by
  constructor
  · intro x hx
    change N (N x) = 0
    rw [show N x = 0 from hx, map_zero]
  · intro hEq
    have hAll : ∀ x, N x = 0 := by
      intro x
      have hx : x ∈ LinearMap.ker (N * N) := by
        rw [hN]
        simp
      have hx' : x ∈ LinearMap.ker N := by
        rw [hEq]
        exact hx
      exact hx'
    apply hN0
    ext x
    exact hAll x

theorem square_zero_endomorphism_range_le_kernel
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Module.End R M) (hN : N * N = 0) :
    LinearMap.range N ≤ LinearMap.ker N := by
  rintro y ⟨x, rfl⟩
  change N (N x) = 0
  rw [show N (N x) = (N * N) x by rfl, hN, LinearMap.zero_apply]

theorem nonzero_square_zero_endomorphism_not_injective
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Module.End R M) (hN : N * N = 0) (hN0 : N ≠ 0) :
    ¬ Function.Injective N := by
  intro hInjective
  apply hN0
  ext x
  apply hInjective
  change N (N x) = N 0
  rw [show N (N x) = (N * N) x by rfl, hN, LinearMap.zero_apply]
  simp

theorem idempotent_endomorphism_split
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P : Module.End R M) (hP : P * P = P) (x : M) :
    P (P x) = P x ∧ P (x - P x) = 0 ∧ x = P x + (x - P x) := by
  have hP_apply : P (P x) = P x := by
    have hx := congrArg (fun T : Module.End R M => T x) hP
    simpa [Module.End.mul_apply] using hx
  refine ⟨hP_apply, ?_, ?_⟩
  · rw [map_sub, hP_apply, sub_self]
  · abel

/-! ## Invariant-subspace consequences of projectors and kernels -/

/-- A nontrivial idempotent commuting with an operator produces a nontrivial
closed invariant subspace on a complex Hilbert space.  This is the precise
operator-theoretic step used when applying an invariant-subspace hypothesis
to a Peirce projector. -/
theorem invariant_subspace_hypothesis_trivializes_commuting_idempotents
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T P : H →L[ℂ] H)
    (hISP : ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
      (∀ x ∈ S, T x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hP : P * P = P) (hcomm : P * T = T * P) : P = 0 ∨ P = 1 := by
  let S : Submodule ℂ H := LinearMap.range (P : H →ₗ[ℂ] H)
  let K : H →ₗ[ℂ] H := ((1 : H →L[ℂ] H) - P : H →L[ℂ] H)
  have hSker : S = LinearMap.ker K := by
    ext y
    simp only [S, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      have hPx : P (P x) = P x := by
        have hx := congrArg (fun f : H →L[ℂ] H => f x) hP
        simpa [mul_apply_eq_comp] using hx
      change P x - P (P x) = 0
      rw [hPx, sub_self]
    · intro hy
      change y - P y = 0 at hy
      exact ⟨y, (sub_eq_zero.mp hy).symm⟩
  have hclosed : IsClosed (S : Set H) := by
    rw [hSker]
    have hpre : (LinearMap.ker K : Set H) =
        ((1 : H →L[ℂ] H) - P) ⁻¹' ({0} : Set H) := by
      ext x
      change (x - P x = 0 ↔ x - P x = 0)
      rfl
    rw [hpre]
    exact isClosed_singleton.preimage ((1 : H →L[ℂ] H) - P).continuous
  have hinv : ∀ y ∈ S, T y ∈ S := by
    rintro y ⟨x, rfl⟩
    refine ⟨T x, ?_⟩
    have hx := congrArg (fun f : H →L[ℂ] H => f x) hcomm
    simpa [mul_apply_eq_comp] using hx
  rcases hISP S hclosed hinv with hbot | htop
  · left
    ext x
    have hx : P x ∈ S := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx
    exact hx
  · right
    ext x
    have hx : x ∈ S := by rw [htop]; trivial
    rw [hSker, LinearMap.mem_ker] at hx
    exact (sub_eq_zero.mp hx).symm

/-- An operator satisfying the invariant-subspace dichotomy on a complex
Hilbert space of dimension at least two has no eigenvectors.  The dimension
hypothesis is stated as properness of each one-dimensional span, avoiding any
finite-dimensional assumption on the ambient space. -/
theorem invariant_subspace_hypothesis_forbids_eigenvectors
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H)
    (hISP : ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
      (∀ x ∈ S, T x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hDim : ∀ v : H, Submodule.span ℂ ({v} : Set H) ≠ ⊤)
    (lam : ℂ) :
    LinearMap.ker ((T - lam • (1 : H →L[ℂ] H) : H →ₗ[ℂ] H)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  have hTv : T v = lam • v := by
    have hzero : T v - lam • v = 0 := hv
    exact sub_eq_zero.mp hzero
  let S : Submodule ℂ H := Submodule.span ℂ ({v} : Set H)
  letI : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
  have hclosed : IsClosed (S : Set H) := Submodule.closed_of_finiteDimensional S
  have hinv : ∀ x ∈ S, T x ∈ S := by
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [map_smul, hTv, smul_smul]
    exact Submodule.smul_mem S (c * lam)
      (Submodule.subset_span (Set.mem_singleton v))
  rcases hISP S hclosed hinv with hbot | htop
  · have hvS : v ∈ S := Submodule.subset_span (Set.mem_singleton v)
    rw [hbot, Submodule.mem_bot] at hvS
    exact hv0 hvS
  · exact hDim v htop

/-- Every complex endomorphism of a finite-dimensional Hilbert space of
dimension at least two has a nontrivial closed invariant subspace. The
construction is the span of an eigenvector; this uses the finite-dimensional
eigenvalue theorem and makes no claim about arbitrary infinite-dimensional
operators. -/
theorem finite_dimensional_complex_operator_has_nontrivial_closed_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
    (T : H →L[ℂ] H)
    (hDim : ∀ v : H, Submodule.span ℂ ({v} : Set H) ≠ ⊤) :
    ∃ S : Submodule ℂ H,
      IsClosed (S : Set H) ∧ S ≠ ⊥ ∧ S ≠ ⊤ ∧ ∀ x ∈ S, T x ∈ S := by
  let Tlin : Module.End ℂ H := T
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Tlin
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have hTv : T v = μ • v := by
    simpa [Tlin] using (Module.End.mem_eigenspace_iff.mp hv)
  let S : Submodule ℂ H := Submodule.span ℂ ({v} : Set H)
  haveI : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
  have hclosed : IsClosed (S : Set H) := Submodule.closed_of_finiteDimensional S
  have hinv : ∀ x ∈ S, T x ∈ S := by
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [map_smul, hTv, smul_smul]
    exact Submodule.smul_mem S (c * μ)
      (Submodule.subset_span (Set.mem_singleton v))
  refine ⟨S, hclosed, ?_, ?_, hinv⟩
  · intro hbot
    have hvS : v ∈ S := Submodule.subset_span (Set.mem_singleton v)
    rw [hbot, Submodule.mem_bot] at hvS
    exact hv0 hvS
  · exact hDim v

/-- A nonzero continuous square-zero operator on a complex Hilbert space has a
nontrivial closed invariant kernel. This turns the algebraic
`range N ≤ ker N` observation above into a subspace covered by the Hilbert ISP
hypothesis. -/
theorem nonzero_square_zero_continuous_map_has_closed_invariant_kernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : H →L[ℂ] H) (hN : N * N = 0) (hN0 : N ≠ 0) :
    let S : Submodule ℂ H := LinearMap.ker (N : H →ₗ[ℂ] H)
    IsClosed (S : Set H) ∧ (∀ x ∈ S, N x ∈ S) ∧ S ≠ ⊥ ∧ S ≠ ⊤ := by
  intro S
  have hex : ∃ x : H, N x ≠ 0 := by
    by_contra h
    push Not at h
    exact hN0 (ContinuousLinearMap.ext h)
  rcases hex with ⟨x₀, hx₀⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpre : (S : Set H) = N ⁻¹' ({0} : Set H) := by
      ext x
      simp [S]
    rw [hpre]
    exact isClosed_singleton.preimage N.continuous
  · intro x hx
    rw [LinearMap.mem_ker]
    have hNx : N (N x) = 0 := by
      have h := congrArg (fun f : H →L[ℂ] H => f x) hN
      simpa [mul_apply_eq_comp] using h
    exact hNx
  · intro hbot
    have hmem : N x₀ ∈ S := by
      rw [LinearMap.mem_ker]
      have h := congrArg (fun f : H →L[ℂ] H => f x₀) hN
      simpa [mul_apply_eq_comp] using h
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx₀ hmem
  · intro htop
    have hx : x₀ ∈ S := by rw [htop]; trivial
    exact hx₀ (by simpa [S, LinearMap.mem_ker] using hx)

theorem finite_matrix_ccr_impossible
    {K : Type*} [Field K] [CharZero K]
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (a b : Matrix n n K) : a * b - b * a ≠ (1 : Matrix n n K) := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [matrix_commutator_trace_zero, Matrix.trace_one] at ht
  have hcard : (Fintype.card n : K) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card n))
  exact hcard ht.symm

theorem jordan_plus_lie_recovers_mul
    [Ring A] (x y : A) :
    (x * y + y * x + (x * y - y * x)) = 2 • (x * y) := by
  module

theorem lie_bracket_eq_zero_iff_commute
    [Ring A] (x y : A) : x * y - y * x = 0 ↔ x * y = y * x := by
  constructor
  · intro h
    exact sub_eq_zero.mp h
  · intro h
    rw [h, sub_self]

theorem lie_bracket_ne_zero_iff_not_commute
    [Ring A] (x y : A) : x * y - y * x ≠ 0 ↔ x * y ≠ y * x := by
  constructor
  · intro h hcomm
    exact h (sub_eq_zero.mpr hcomm)
  · intro h hzero
    exact h (sub_eq_zero.mp hzero)

theorem inner_inverse_iff_kantor_defect_zero
    [Ring A] (x y : A) :
    x * y * x = x ↔ x - x * y * x = 0 := by
  constructor
  · intro h
    rw [h, sub_self]
  · intro h
    have h' : x = x * y * x := eq_of_sub_eq_zero h
    exact h'.symm

end InfoGeometry.Canonical.CounterexampleAlternatives
