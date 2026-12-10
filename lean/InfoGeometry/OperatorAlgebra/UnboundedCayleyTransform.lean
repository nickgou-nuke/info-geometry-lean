/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar

set_option autoImplicit false

/-!
# The von Neumann Cayley transform of an unbounded symmetric operator

Owner: `InfoGeometry.OperatorAlgebra.UnboundedCayleyTransform`.
Reused owner: `InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar`
(`IsSymmetric`, `HasDenseDomain`, `isSelfAdjoint_of_surjective_add_sub_I`).

For a (possibly unbounded) partially defined operator `T : H →ₗ.[ℂ] H` on a complex inner
product space we work with the two linear maps on `T.domain`

* `plusI T x = T x + i x`,  `minusI T x = T x - i x`.

Main results (all for the actual `LinearPMap` carrier, no bounded surrogate):

1. `norm_plusI_sq`, `norm_minusI_sq`: if `T` is symmetric,
   `‖(T ± i)x‖² = ‖T x‖² + ‖x‖²`; hence `T ± i` are injective.
2. `cayley T hT : H →ₗ.[ℂ] H`, the Cayley transform `U = (T - i)(T + i)⁻¹`, defined on
   `range (T + i)` by `U ((T + i) x) = (T - i) x` (`cayley_apply`). It is isometric
   (`cayley_norm_eq`), has range `range (T - i)` (`range_cayley`), `1 - U` is injective
   (`one_sub_cayley_injective`) and `T` is recovered by the graph identities
   `(1 - U) y = 2 i x`, `2 i T x = i (1 + U) y` for `y = (T + i) x` (`cayley_recover`).
3. Deficiency subspaces (`T` densely defined):
   `y ⟂ range (T + i) ↔ y ∈ dom T† ∧ T† y = i y` (`orthogonal_range_plusI_iff`) and
   `y ⟂ range (T - i) ↔ y ∈ dom T† ∧ T† y = -i y` (`orthogonal_range_minusI_iff`).
4. Closed range: if `T` is symmetric and closed, `range (T ± i)` is closed
   (`isClosed_range_plusI`, `isClosed_range_minusI`).
5. von Neumann criterion (`isSelfAdjoint_iff_cayley_unitary`): on a Hilbert space, a densely
   defined symmetric `T` is self-adjoint iff its Cayley transform is everywhere defined and
   surjective, i.e. `U` is unitary.
6. Concrete witness (`scalarOp`): for real `r`, the Cayley transform of `r • id` is
   multiplication by `(r - i) / (r + i)`.

Not claimed here (see `UnboundedCayleyBoundaries`): deficiency-index classification of all
self-adjoint extensions, Stone's theorem via the Cayley transform, and the Tomita modular
operator `log Δ` treated as an unbounded self-adjoint generator.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.UnboundedCayleyTransform

open scoped InnerProductSpace ComplexConjugate
open LinearPMap
open InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## 1. The maps `T ± i` on the domain -/

/-- `T + i` as a linear map on `T.domain`. -/
def plusI (T : H →ₗ.[ℂ] H) : T.domain →ₗ[ℂ] H :=
  T.toFun + Complex.I • T.domain.subtype

/-- `T - i` as a linear map on `T.domain`. -/
def minusI (T : H →ₗ.[ℂ] H) : T.domain →ₗ[ℂ] H :=
  T.toFun - Complex.I • T.domain.subtype

@[simp] theorem plusI_apply (T : H →ₗ.[ℂ] H) (x : T.domain) :
    plusI T x = T x + Complex.I • (x : H) := rfl

@[simp] theorem minusI_apply (T : H →ₗ.[ℂ] H) (x : T.domain) :
    minusI T x = T x - Complex.I • (x : H) := rfl

variable {T : H →ₗ.[ℂ] H}

/-- For a symmetric operator the quadratic form `⟪T x, x⟫` is real. -/
theorem inner_self_im_eq_zero (hT : IsSymmetric T) (x : T.domain) :
    (⟪T x, (x : H)⟫_ℂ).im = 0 := by
  have h1 : ⟪T x, (x : H)⟫_ℂ = ⟪(x : H), T x⟫_ℂ := hT x x
  have h2 : ⟪(x : H), T x⟫_ℂ = conj ⟪T x, (x : H)⟫_ℂ := (inner_conj_symm _ _).symm
  have h3 := congrArg Complex.im (h1.trans h2)
  rw [Complex.conj_im] at h3
  linarith

theorem re_inner_I_smul_eq_zero (hT : IsSymmetric T) (x : T.domain) :
    RCLike.re ⟪T x, Complex.I • (x : H)⟫_ℂ = 0 := by
  rw [inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im,
    inner_self_im_eq_zero hT x]
  ring

/-- `‖(T + i) x‖² = ‖T x‖² + ‖x‖²` for symmetric `T`. -/
theorem norm_plusI_sq (hT : IsSymmetric T) (x : T.domain) :
    ‖plusI T x‖ ^ 2 = ‖T x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  rw [plusI_apply, norm_add_sq (𝕜 := ℂ), re_inner_I_smul_eq_zero hT x, norm_smul,
    Complex.norm_I, one_mul]
  ring

/-- `‖(T - i) x‖² = ‖T x‖² + ‖x‖²` for symmetric `T`. -/
theorem norm_minusI_sq (hT : IsSymmetric T) (x : T.domain) :
    ‖minusI T x‖ ^ 2 = ‖T x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  rw [minusI_apply, norm_sub_sq (𝕜 := ℂ), re_inner_I_smul_eq_zero hT x, norm_smul,
    Complex.norm_I, one_mul]
  ring

theorem norm_plusI_eq_norm_minusI (hT : IsSymmetric T) (x : T.domain) :
    ‖plusI T x‖ = ‖minusI T x‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    ((norm_plusI_sq hT x).trans (norm_minusI_sq hT x).symm)

private theorem le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) (ha : 0 ≤ a) :
    a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb two_ne_zero).mp h

theorem norm_le_norm_plusI (hT : IsSymmetric T) (x : T.domain) :
    ‖(x : H)‖ ≤ ‖plusI T x‖ :=
  le_of_sq_le_sq' (norm_nonneg _)
    (by rw [norm_plusI_sq hT x]; nlinarith [sq_nonneg ‖T x‖]) (norm_nonneg _)

theorem norm_T_le_norm_plusI (hT : IsSymmetric T) (x : T.domain) :
    ‖T x‖ ≤ ‖plusI T x‖ :=
  le_of_sq_le_sq' (norm_nonneg _)
    (by rw [norm_plusI_sq hT x]; nlinarith [sq_nonneg ‖(x : H)‖]) (norm_nonneg _)

theorem norm_le_norm_minusI (hT : IsSymmetric T) (x : T.domain) :
    ‖(x : H)‖ ≤ ‖minusI T x‖ :=
  (norm_le_norm_plusI hT x).trans (norm_plusI_eq_norm_minusI hT x).le

theorem norm_T_le_norm_minusI (hT : IsSymmetric T) (x : T.domain) :
    ‖T x‖ ≤ ‖minusI T x‖ :=
  (norm_T_le_norm_plusI hT x).trans (norm_plusI_eq_norm_minusI hT x).le

private theorem eq_zero_of_norm_le {x : T.domain} {v : H} (hle : ‖(x : H)‖ ≤ ‖v‖)
    (hv : v = 0) : x = 0 := by
  rw [hv, norm_zero] at hle
  exact Subtype.ext (norm_le_zero_iff.mp hle)

theorem plusI_injective (hT : IsSymmetric T) : Function.Injective (plusI T) :=
  (injective_iff_map_eq_zero (plusI T)).mpr fun x hx =>
    eq_zero_of_norm_le (norm_le_norm_plusI hT x) hx

theorem minusI_injective (hT : IsSymmetric T) : Function.Injective (minusI T) :=
  (injective_iff_map_eq_zero (minusI T)).mpr fun x hx =>
    eq_zero_of_norm_le (norm_le_norm_minusI hT x) hx

theorem plusI_sub_minusI (x : T.domain) :
    plusI T x - minusI T x = (2 * Complex.I) • (x : H) := by
  rw [plusI_apply, minusI_apply, two_mul, add_smul]
  abel

theorem plusI_add_minusI (x : T.domain) :
    plusI T x + minusI T x = (2 : ℂ) • T x := by
  rw [plusI_apply, minusI_apply, two_smul]
  abel

/-! ## 2. The Cayley transform -/

/-- The Cayley transform `U = (T - i)(T + i)⁻¹` of a symmetric operator, as a partially defined
operator with domain `range (T + i)`. -/
def cayley (T : H →ₗ.[ℂ] H) (hT : IsSymmetric T) : H →ₗ.[ℂ] H where
  domain := LinearMap.range (plusI T)
  toFun := (minusI T).comp (LinearEquiv.ofInjective (plusI T) (plusI_injective hT)).symm.toLinearMap

theorem cayley_domain (hT : IsSymmetric T) :
    (cayley T hT).domain = LinearMap.range (plusI T) := rfl

private theorem exists_plusI (hT : IsSymmetric T) (y : (cayley T hT).domain) :
    ∃ x : T.domain, ⟨plusI T x, LinearMap.mem_range_self _ x⟩ = y := by
  have hy : (y : H) ∈ LinearMap.range (plusI T) := by
    simpa [cayley_domain hT] using y.2
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
  exact ⟨x, Subtype.ext hx⟩

/-- Defining identity `U ((T + i) x) = (T - i) x`. -/
theorem cayley_apply (hT : IsSymmetric T) (x : T.domain) :
    cayley T hT ⟨plusI T x, LinearMap.mem_range_self _ x⟩ = minusI T x := by
  have h : (⟨plusI T x, LinearMap.mem_range_self _ x⟩ : LinearMap.range (plusI T)) =
      LinearEquiv.ofInjective (plusI T) (plusI_injective hT) x := rfl
  change minusI T ((LinearEquiv.ofInjective (plusI T) (plusI_injective hT)).symm
    ⟨plusI T x, LinearMap.mem_range_self _ x⟩) = _
  rw [h, LinearEquiv.symm_apply_apply]

theorem cayley_norm_eq (hT : IsSymmetric T) (y : (cayley T hT).domain) :
    ‖cayley T hT y‖ = ‖(y : H)‖ := by
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.2
  have hy : y = ⟨plusI T x, LinearMap.mem_range_self _ x⟩ := Subtype.ext hx.symm
  rw [hy, cayley_apply]
  exact (norm_plusI_eq_norm_minusI hT x).symm

/-- The range of the Cayley transform is `range (T - i)`. -/
theorem range_cayley (hT : IsSymmetric T) :
    LinearMap.range (cayley T hT).toFun = LinearMap.range (minusI T) := by
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.2
    have hy : y = ⟨plusI T x, LinearMap.mem_range_self _ x⟩ := Subtype.ext hx.symm
    rw [hy]
    exact ⟨x, (cayley_apply hT x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨plusI T x, LinearMap.mem_range_self _ x⟩, cayley_apply hT x⟩

/-- Graph identities recovering `T` from `U`: for `y = (T + i) x`,
`(1 - U) y = 2 i x` and `2 i T x = i (1 + U) y`, i.e. `T = i (1 + U)(1 - U)⁻¹`. -/
theorem cayley_recover (hT : IsSymmetric T) (x : T.domain) :
    plusI T x - cayley T hT ⟨plusI T x, LinearMap.mem_range_self _ x⟩ =
        (2 * Complex.I) • (x : H) ∧
      (2 * Complex.I) • T x =
        Complex.I • (plusI T x + cayley T hT ⟨plusI T x, LinearMap.mem_range_self _ x⟩) := by
  rw [cayley_apply]
  refine ⟨plusI_sub_minusI x, ?_⟩
  rw [plusI_add_minusI, smul_smul, mul_comm]

/-- `1 - U` is injective on the domain of the Cayley transform. -/
theorem one_sub_cayley_injective (hT : IsSymmetric T) (y : (cayley T hT).domain)
    (hy : (y : H) - cayley T hT y = 0) : (y : H) = 0 := by
  obtain ⟨x, rfl⟩ := exists_plusI hT y
  have h := (cayley_recover hT x).1
  change plusI T x - cayley T hT ⟨plusI T x, _⟩ = 0 at hy
  rw [hy] at h
  have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hx : (x : H) = 0 := (smul_eq_zero.mp h.symm).resolve_left h2I
  have hx' : x = 0 := Subtype.ext hx
  change plusI T x = 0
  rw [hx', _root_.map_zero]

/-! ## 3. Deficiency subspaces -/

theorem orthogonal_range_plusI_iff [CompleteSpace H] (hd : HasDenseDomain T) (y : H) :
    (∀ x : T.domain, ⟪y, plusI T x⟫_ℂ = 0) ↔
      ∃ hy : y ∈ T†.domain, T† ⟨y, hy⟩ = Complex.I • y := by
  constructor
  · intro h
    have hw : ∀ x : T.domain, ⟪Complex.I • y, (x : H)⟫_ℂ = ⟪y, T x⟫_ℂ := by
      intro x
      have hx := h x
      rw [plusI_apply, inner_add_right, inner_smul_right] at hx
      rw [inner_smul_left, Complex.conj_I]
      linear_combination -hx
    have hmem : y ∈ T†.domain := mem_adjoint_domain_of_exists y ⟨Complex.I • y, hw⟩
    exact ⟨hmem, adjoint_apply_eq hd ⟨y, hmem⟩ hw⟩
  · rintro ⟨hy, hTy⟩ x
    have hfa := adjoint_isFormalAdjoint hd ⟨y, hy⟩ x
    rw [hTy] at hfa
    change ⟪Complex.I • y, (x : H)⟫_ℂ = ⟪y, T x⟫_ℂ at hfa
    rw [plusI_apply, inner_add_right, inner_smul_right, ← hfa, inner_smul_left, Complex.conj_I]
    ring

theorem orthogonal_range_minusI_iff [CompleteSpace H] (hd : HasDenseDomain T) (y : H) :
    (∀ x : T.domain, ⟪y, minusI T x⟫_ℂ = 0) ↔
      ∃ hy : y ∈ T†.domain, T† ⟨y, hy⟩ = (-Complex.I) • y := by
  constructor
  · intro h
    have hw : ∀ x : T.domain, ⟪(-Complex.I) • y, (x : H)⟫_ℂ = ⟪y, T x⟫_ℂ := by
      intro x
      have hx := h x
      rw [minusI_apply, inner_sub_right, inner_smul_right] at hx
      rw [inner_smul_left, _root_.map_neg, Complex.conj_I]
      linear_combination -hx
    have hmem : y ∈ T†.domain := mem_adjoint_domain_of_exists y ⟨(-Complex.I) • y, hw⟩
    exact ⟨hmem, adjoint_apply_eq hd ⟨y, hmem⟩ hw⟩
  · rintro ⟨hy, hTy⟩ x
    have hfa := adjoint_isFormalAdjoint hd ⟨y, hy⟩ x
    rw [hTy] at hfa
    change ⟪(-Complex.I) • y, (x : H)⟫_ℂ = ⟪y, T x⟫_ℂ at hfa
    rw [minusI_apply, inner_sub_right, inner_smul_right, ← hfa, inner_smul_left, _root_.map_neg,
      Complex.conj_I]
    ring

/-- For a self-adjoint operator both deficiency subspaces vanish. -/
theorem deficiency_trivial_of_isSelfAdjoint [CompleteSpace H] (hT : IsSymmetric T)
    (hsa : IsSelfAdjoint T) (c : ℂ) (hc : c = Complex.I ∨ c = -Complex.I) (y : H)
    (hy : y ∈ T†.domain) (hTy : T† ⟨y, hy⟩ = c • y) : y = 0 := by
  have hd : HasDenseDomain T := hsa.dense_domain
  have hadj : T† = T := hsa
  have hyT : y ∈ T.domain := by rw [← hadj]; exact hy
  have hle : T ≤ T† := hT.le_adjoint hd
  have hval : T ⟨y, hyT⟩ = c • y := (hle.2 (x := ⟨y, hyT⟩) (y := ⟨y, hy⟩) rfl).trans hTy
  rcases hc with rfl | rfl
  · have h0 : minusI T ⟨y, hyT⟩ = 0 := by
      rw [minusI_apply, hval]; exact sub_self _
    have := minusI_injective hT (h0.trans (_root_.map_zero _).symm)
    exact congrArg Subtype.val this
  · have h0 : plusI T ⟨y, hyT⟩ = 0 := by
      rw [plusI_apply, hval, neg_smul]; exact neg_add_cancel _
    have := plusI_injective hT (h0.trans (_root_.map_zero _).symm)
    exact congrArg Subtype.val this

/-! ## 4. Closed range -/

private theorem isClosed_range_of_bounds [CompleteSpace H] (hcl : T.IsClosed)
    (A : T.domain →ₗ[ℂ] H) (c : ℂ) (hA : ∀ x : T.domain, A x = T x + c • (x : H))
    (hb1 : ∀ x : T.domain, ‖(x : H)‖ ≤ ‖A x‖) (hb2 : ∀ x : T.domain, ‖T x‖ ≤ ‖A x‖) :
    IsClosed (LinearMap.range A : Set H) := by
  refine isSeqClosed_iff_isClosed.mp fun u y hu hlim => ?_
  choose x hx using fun n => LinearMap.mem_range.mp (hu n)
  have hcu : CauchySeq u := hlim.cauchySeq
  have hd : ∀ m n, ‖u m - u n‖ = ‖A (x m - x n)‖ := by
    intro m n; rw [_root_.map_sub, hx, hx]
  have hcx : CauchySeq fun n => (x n : H) := by
    rw [Metric.cauchySeq_iff] at hcu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hb1 (x m - x n)
    rw [← hd] at h1
    rw [dist_eq_norm]
    have h2 := hN m hm n hn
    rw [dist_eq_norm] at h2
    exact lt_of_le_of_lt (by simpa using h1) h2
  have hcT : CauchySeq fun n => T (x n) := by
    rw [Metric.cauchySeq_iff] at hcu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hb2 (x m - x n)
    rw [← hd, LinearPMap.map_sub] at h1
    rw [dist_eq_norm]
    have h2 := hN m hm n hn
    rw [dist_eq_norm] at h2
    exact lt_of_le_of_lt h1 h2
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcx
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcT
  have hgraph : (a, b) ∈ T.graph :=
    hcl.mem_of_tendsto (ha.prodMk_nhds hb) (Filter.Eventually.of_forall fun n => T.mem_graph (x n))
  obtain ⟨a', ha'1, ha'2⟩ := (T.mem_graph_iff).mp hgraph
  have hlim' : Filter.Tendsto u Filter.atTop (nhds (b + c • a)) := by
    have hu_eq : u = fun n => T (x n) + c • (x n : H) := funext fun n => (hx n).symm.trans (hA _)
    rw [hu_eq]
    exact hb.add (ha.const_smul c)
  have hy : y = b + c • a := tendsto_nhds_unique hlim hlim'
  refine ⟨a', ?_⟩
  rw [hA, hy]
  change T a' + c • (a' : H) = b + c • a
  rw [ha'2]
  rw [show ((a' : H)) = a from ha'1]

theorem isClosed_range_plusI [CompleteSpace H] (hT : IsSymmetric T) (hcl : T.IsClosed) :
    IsClosed (LinearMap.range (plusI T) : Set H) :=
  isClosed_range_of_bounds hcl (plusI T) Complex.I (fun _ => rfl)
    (norm_le_norm_plusI hT) (norm_T_le_norm_plusI hT)

theorem isClosed_range_minusI [CompleteSpace H] (hT : IsSymmetric T) (hcl : T.IsClosed) :
    IsClosed (LinearMap.range (minusI T) : Set H) :=
  isClosed_range_of_bounds hcl (minusI T) (-Complex.I)
    (fun x => by rw [minusI_apply, neg_smul, sub_eq_add_neg])
    (norm_le_norm_minusI hT) (norm_T_le_norm_minusI hT)

/-! ## 5. von Neumann criterion -/

private theorem range_eq_top_of_closed_of_orth [CompleteSpace H] (K : Submodule ℂ H)
    (hK : IsClosed (K : Set H)) (horth : ∀ y : H, (∀ u ∈ K, ⟪y, u⟫_ℂ = 0) → y = 0) : K = ⊤ := by
  rw [← hK.submodule_topologicalClosure_eq, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  exact horth y ((Submodule.mem_orthogonal' K y).mp hy)

theorem range_plusI_eq_top_of_isSelfAdjoint [CompleteSpace H] (hT : IsSymmetric T)
    (hsa : IsSelfAdjoint T) : LinearMap.range (plusI T) = ⊤ := by
  refine range_eq_top_of_closed_of_orth _ (isClosed_range_plusI hT hsa.isClosed) fun y hy => ?_
  obtain ⟨hmem, hTy⟩ := (orthogonal_range_plusI_iff hsa.dense_domain y).mp
    fun x => hy _ (LinearMap.mem_range_self _ x)
  exact deficiency_trivial_of_isSelfAdjoint hT hsa _ (Or.inl rfl) y hmem hTy

theorem range_minusI_eq_top_of_isSelfAdjoint [CompleteSpace H] (hT : IsSymmetric T)
    (hsa : IsSelfAdjoint T) : LinearMap.range (minusI T) = ⊤ := by
  refine range_eq_top_of_closed_of_orth _ (isClosed_range_minusI hT hsa.isClosed) fun y hy => ?_
  obtain ⟨hmem, hTy⟩ := (orthogonal_range_minusI_iff hsa.dense_domain y).mp
    fun x => hy _ (LinearMap.mem_range_self _ x)
  exact deficiency_trivial_of_isSelfAdjoint hT hsa _ (Or.inr rfl) y hmem hTy

/-- **von Neumann criterion.** A densely defined symmetric operator on a Hilbert space is
self-adjoint iff its Cayley transform is defined everywhere and surjective (hence unitary,
by `cayley_norm_eq`). -/
theorem isSelfAdjoint_iff_cayley_unitary [CompleteSpace H] (hT : IsSymmetric T)
    (hd : HasDenseDomain T) :
    IsSelfAdjoint T ↔
      (cayley T hT).domain = ⊤ ∧ LinearMap.range (cayley T hT).toFun = ⊤ := by
  rw [range_cayley]
  show IsSelfAdjoint T ↔ LinearMap.range (plusI T) = ⊤ ∧ LinearMap.range (minusI T) = ⊤
  constructor
  · intro hsa
    exact ⟨range_plusI_eq_top_of_isSelfAdjoint hT hsa, range_minusI_eq_top_of_isSelfAdjoint hT hsa⟩
  · rintro ⟨hp, hm⟩
    refine isSelfAdjoint_of_surjective_add_sub_I hT hd (fun φ => ?_) (fun φ => ?_)
    · obtain ⟨ψ, hψ⟩ := LinearMap.range_eq_top.mp hp φ
      exact ⟨ψ, hψ⟩
    · obtain ⟨ψ, hψ⟩ := LinearMap.range_eq_top.mp hm φ
      exact ⟨ψ, hψ⟩

/-! ## 6. Concrete witness: real scalar operators -/

/-- The everywhere defined operator `r • id` for real `r`. -/
def scalarOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : ℝ) :
    H →ₗ.[ℂ] H :=
  ((r : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)).toPMap ⊤

theorem scalarOp_apply (r : ℝ) (x : (scalarOp H r).domain) :
    scalarOp H r x = (r : ℂ) • (x : H) := rfl

theorem scalarOp_isSymmetric (r : ℝ) : IsSymmetric (scalarOp H r) := by
  intro x y
  rw [scalarOp_apply, scalarOp_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem scalar_add_I_ne_zero (r : ℝ) : (r : ℂ) + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

/-- The Cayley transform of `r • id` is multiplication by `(r - i)/(r + i)`. -/
theorem cayley_scalarOp (r : ℝ) (y : (cayley (scalarOp H r) (scalarOp_isSymmetric r)).domain) :
    cayley (scalarOp H r) (scalarOp_isSymmetric r) y =
      (((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I)) • (y : H) := by
  obtain ⟨x, rfl⟩ := exists_plusI (scalarOp_isSymmetric (H := H) r) y
  rw [cayley_apply]
  change minusI (scalarOp H r) x =
    (((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I)) • plusI (scalarOp H r) x
  rw [minusI_apply, plusI_apply, scalarOp_apply, ← sub_smul, ← add_smul, smul_smul,
    div_mul_cancel₀ _ (scalar_add_I_ne_zero r)]

/-- The Cayley transform of `r • id` is everywhere defined. -/
theorem cayley_scalarOp_domain_eq_top (r : ℝ) :
    (cayley (scalarOp H r) (scalarOp_isSymmetric r)).domain = ⊤ := by
  rw [cayley_domain, eq_top_iff]
  intro v _
  refine ⟨⟨(((r : ℂ) + Complex.I)⁻¹) • v, Submodule.mem_top⟩, ?_⟩
  rw [plusI_apply, scalarOp_apply]
  change (r : ℂ) • ((((r : ℂ) + Complex.I)⁻¹) • v) +
    Complex.I • ((((r : ℂ) + Complex.I)⁻¹) • v) = v
  rw [← add_smul, smul_smul, mul_inv_cancel₀ (scalar_add_I_ne_zero r), one_smul]

/-! ## 7. Explicit `BUCKET 3` boundaries -/

/-- Typed boundary targets for results not proved in this module. -/
def UnboundedCayleyBoundaries : Type :=
  Prop × Prop × Prop

def UnboundedCayleyBoundaries.deficiencyIndexExtensionClassification
    (b : UnboundedCayleyBoundaries) : Prop := b.1
def UnboundedCayleyBoundaries.stoneViaCayleyFunctionalCalculus
    (b : UnboundedCayleyBoundaries) : Prop := b.2.1
def UnboundedCayleyBoundaries.tomitaLogModularGenerator
    (b : UnboundedCayleyBoundaries) : Prop := b.2.2

end InfoGeometry.OperatorAlgebra.UnboundedCayleyTransform

end
