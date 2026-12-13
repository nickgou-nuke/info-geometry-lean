/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.ERHArithmeticTensor.PrimeDivisibilityAndVandermonde
import InfoGeometry.Algebra.Grothendieck
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

/-!
# Cantor Addresses, Lattice Quotients, Clifford Collapse, Finite-Set K₀, and Indicator Rank

Adapts the genuinely new mathematical constructions from the Cantor-Clifford-Lattice-Rank
framework onto the `mathlib-v4.36.0` repository, reusing
`InfoGeometry.Arithmetic.ERHArithmeticTensor.hiddenDependenceMatrix`:

1. **Cantor binary addresses and full mesh-`3⁻ⁿ` grid**:
   - `cantorNumerator w = ∑ i, (if w i then 2 else 0) * 3 ^ i` is injective (`2^n` points),
     always even, and divisible by `3` iff `w 0 = false`.
   - The full Cantor grid `cantorGridSet n = cantorLeftSet n ∪ (cantorLeftSet n).image (· + 1)`
     is a disjoint even/odd union of cardinality `2 ^ (n + 1)`, yielding `2 ^ ((n + 1) * d)` grid
     points in dimension `d`.
2. **Hidden-dependence lattice quotient and `𝔽_p` kernel jump**:
   - Reuses `InfoGeometry.Arithmetic.ERHArithmeticTensor.hiddenDependenceMatrix D`:
     `y ∈ range (mulVecLin H_D) ↔ D ∣ y 1 - y 0`.
   - Constructs `hiddenDependenceQuotientEquiv : (ℤ² ⧸ range H_D) ≃+ ZMod D`.
   - Computes `Fintype.card {v : Fin 2 → ZMod p // (hiddenDependenceMatrix (D : ZMod p)).mulVec v = 0}`
     as `if (p : ℤ) ∣ D then p else 1`.
3. **Doubled tensor words, Clifford collapse, and `no_clifford_readout`**:
   - On `ℚ²` with `Q(x) = x₀² + x₁²`, doubled words `doubledTensorWord w` are linearly independent
     in `TensorAlgebra ℚ (Fin 2 → ℚ)` (via `MonoidAlgebra ℚ (FreeMonoid Bool)`), yet all collapse
     to `1` under `cliffordLift : TensorAlgebra →ₐ CliffordAlgebra planeQuadForm`, while
     `ι e₀ * ι e₁ = -(ι e₁ * ι e₀)`.
   - `no_clifford_readout`: no function `f : CliffordAlgebra planeQuadForm → ℕ` can recover
     `|ker H_{a(w)}(𝔽₃)|` from `cliffordLift (doubledTensorWord w)` at positive depth `n > 0`.
4. **Universal Grothendieck group reuse (`InfoGeometry.Algebra.Grothendieck`)**:
   - Reuses `Grothendieck ℕ`, `grothendieckMap ℕ`, and `grothendieckEquivInt : Grothendieck ℕ ≃+ ℤ`
     from `InfoGeometry.Algebra.Grothendieck` to establish the additive fiber count
     `∑ w, |ker H_{a(w)}(𝔽₃)| = 2 * 2^n` and `[E_n] - [A_n] = [A_n]` in `Grothendieck ℕ`.
5. **Field-independent indicator-matrix rank `rank_K M_f = |im f|`**:
   - For any finite observation `f : α → β` and any field `K`,
     `(indicatorMatrix K f).rank = (Finset.univ.image f).card`.

## Scope & Open Debt Boundary (`[bucket_3_open_debt]`)
- `[bucket_3_open_debt]`: `no_clifford_readout` is an encoding-specific obstruction for doubled
  words `e_{w_i} e_{w_i}` (not a universal impossibility theorem on `CliffordAlgebra`);
  `Grothendieck ℕ` (`InfoGeometry.Algebra.Grothendieck`) records finite-set cardinality rather than motivic `K₀(Var)` or
  a Frobenius trace formula; and complex para-Kähler / split-incidence geometry already lives in
  `InfoGeometry.Twistor.TwistorJonesCayleyCoherencyBridge`.
-/

noncomputable section

namespace InfoGeometry.Cantor.CantorCliffordLatticeRankBridge

open InfoGeometry.Arithmetic.ERHArithmeticTensor
open scoped BigOperators Matrix

/-! ## Section 1: Cantor Binary Addresses and Full Mesh-`3⁻ⁿ` Grid -/

/-- Cantor base-3 numerator attached to a depth-`n` binary word `w : Fin n → Bool`. -/
def cantorNumerator {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, (if w i then 2 else 0) * 3 ^ (i : ℕ)

private lemma cantorNumerator_succ {n : ℕ} (w : Fin (n + 1) → Bool) :
    cantorNumerator w =
      (if w 0 then 2 else 0) + 3 * cantorNumerator (fun i : Fin n => w i.succ) := by
  rw [cantorNumerator, Fin.sum_univ_succ, cantorNumerator, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `cantorNumerator` distinguishes all `2^n` depth-`n` binary addresses. -/
theorem cantorNumerator_injective {n : ℕ} : Function.Injective (@cantorNumerator n) := by
  induction n with
  | zero =>
    intro w₁ w₂ _
    exact Subsingleton.elim w₁ w₂
  | succ n ih =>
    intro w₁ w₂ h
    rw [cantorNumerator_succ, cantorNumerator_succ] at h
    have hmod := congrArg (· % 3) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
    have hw0 : w₁ 0 = w₂ 0 := by
      cases hw1 : w₁ 0 <;> cases hw2 : w₂ 0 <;>
        simp [hw1, hw2] at hmod ⊢
    rw [hw0] at h
    have hmul :
        3 * cantorNumerator (fun i : Fin n => w₁ i.succ) =
          3 * cantorNumerator (fun i : Fin n => w₂ i.succ) :=
      Nat.add_left_cancel h
    have htail :
        cantorNumerator (fun i : Fin n => w₁ i.succ) =
          cantorNumerator (fun i : Fin n => w₂ i.succ) :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) hmul
    have hsucc : (fun i : Fin n => w₁ i.succ) = (fun i : Fin n => w₂ i.succ) := ih htail
    funext i
    refine Fin.cases ?_ ?_ i
    · exact hw0
    · intro j
      exact congrFun hsucc j

/-- Every Cantor left-endpoint numerator is even. -/
theorem cantorNumerator_even {n : ℕ} (w : Fin n → Bool) : Even (cantorNumerator w) := by
  induction n with
  | zero =>
    simp [cantorNumerator]
  | succ n ih =>
    rw [cantorNumerator_succ]
    obtain ⟨k, hk⟩ := ih (fun i : Fin n => w i.succ)
    cases hw0 : w 0
    · refine ⟨3 * k, ?_⟩; rw [hk]; simp; ring
    · refine ⟨1 + 3 * k, ?_⟩; rw [hk]; simp; ring

/-- At positive depth, `3 ∣ cantorNumerator w` holds iff the least-significant ternary digit is `0`. -/
theorem cantorNumerator_dvd_three_iff {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    3 ∣ cantorNumerator w ↔ w ⟨0, hn⟩ = false := by
  cases n with
  | zero => cases hn
  | succ m =>
    have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0, cantorNumerator_succ]
    rw [Nat.dvd_add_left (dvd_mul_right 3 _)]
    cases hw0 : w 0 <;> simp

/-- Set of `2^n` Cantor left-endpoint numerators at depth `n`. -/
def cantorLeftSet (n : ℕ) : Finset ℕ :=
  Finset.univ.image (@cantorNumerator n)

/-- Cardinality of `cantorLeftSet n` is `2^n`. -/
theorem card_cantorLeftSet (n : ℕ) : (cantorLeftSet n).card = 2 ^ n := by
  rw [cantorLeftSet, Finset.card_image_of_injective _ cantorNumerator_injective,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Full mesh-`3⁻ⁿ` Cantor grid numerators `G_n = A_n ∪ (A_n + 1)`. -/
def cantorGridSet (n : ℕ) : Finset ℕ :=
  cantorLeftSet n ∪ (cantorLeftSet n).image (· + 1)

/-- Left endpoints (even) and right endpoints (odd) are disjoint. -/
theorem disjoint_cantorLeft_succ (n : ℕ) :
    Disjoint (cantorLeftSet n) ((cantorLeftSet n).image (· + 1)) := by
  rw [Finset.disjoint_left]
  intro x hxLeft hxRight
  simp only [cantorLeftSet, Finset.mem_image, Finset.mem_univ, true_and] at hxLeft hxRight
  obtain ⟨w₁, rfl⟩ := hxLeft
  obtain ⟨a, ⟨w₂, rfl⟩, ha⟩ := hxRight
  obtain ⟨k₁, hk₁⟩ := cantorNumerator_even w₁
  obtain ⟨k₂, hk₂⟩ := cantorNumerator_even w₂
  omega

/-- The full depth-`n` Cantor grid has cardinality `2^(n+1)`. -/
theorem card_cantorGridSet (n : ℕ) : (cantorGridSet n).card = 2 ^ (n + 1) := by
  have hinj : Function.Injective (· + 1 : ℕ → ℕ) := fun _ _ h => Nat.add_right_cancel h
  rw [cantorGridSet, Finset.card_union_of_disjoint (disjoint_cantorLeft_succ n),
    Finset.card_image_of_injective _ hinj, card_cantorLeftSet]
  ring

/-- In dimension `d`, the full mesh-`3⁻ⁿ` Cantor grid product has `2^((n+1) * d)` points. -/
theorem card_cantorGridProduct (n d : ℕ) :
    (Fintype.piFinset (fun _ : Fin d => cantorGridSet n)).card = 2 ^ ((n + 1) * d) := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, card_cantorGridSet, pow_mul]

/-! ## Section 2: Lattice Quotient `ℤ² / H_D ℤ² ≃+ ℤ / D ℤ` and `𝔽_p` Kernel Jump -/

private lemma hiddenDependence_mulVec_apply {R : Type*} [CommRing R] (D : R) (x : Fin 2 → R) :
    (hiddenDependenceMatrix D).mulVec x 0 = x 0 + x 1 ∧
      (hiddenDependenceMatrix D).mulVec x 1 = x 0 + (1 + D) * x 1 := by
  simp [hiddenDependenceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Membership characterization for `H_D ℤ²`: `y ∈ H_D ℤ² ↔ D ∣ y₁ - y₀`. -/
theorem mem_hiddenDependence_range_iff (D : ℤ) (y : Fin 2 → ℤ) :
    (∃ x : Fin 2 → ℤ, (hiddenDependenceMatrix D).mulVec x = y) ↔ D ∣ y 1 - y 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨h0, h1⟩ := hiddenDependence_mulVec_apply D x
    rw [h0, h1]
    refine ⟨x 1, ?_⟩
    ring
  · rintro ⟨q, hq⟩
    refine ⟨![y 0 - q, q], ?_⟩
    ext i
    fin_cases i
    · obtain ⟨h0, _⟩ := hiddenDependence_mulVec_apply D ![y 0 - q, q]
      simp [h0]
    · obtain ⟨_, h1⟩ := hiddenDependence_mulVec_apply D ![y 0 - q, q]
      simp [h1]
      linarith

private def diffZModHom (D : ℕ) : (Fin 2 → ℤ) →+ ZMod D where
  toFun y := ((y 1 - y 0 : ℤ) : ZMod D)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply]
    push_cast
    ring

private lemma diffZModHom_surjective (D : ℕ) : Function.Surjective (diffZModHom D) := by
  intro c
  refine ⟨![0, c.valMinAbs], ?_⟩
  simp [diffZModHom]

private lemma diffZModHom_ker_eq_range (D : ℕ) :
    (diffZModHom D).ker =
      (LinearMap.range (Matrix.mulVecLin (hiddenDependenceMatrix (D : ℤ)))).toAddSubgroup := by
  ext y
  rw [AddMonoidHom.mem_ker, diffZModHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  exact (mem_hiddenDependence_range_iff (D : ℤ) y).symm

/-- Canonical additive quotient equivalence `ℤ² / H_D ℤ² ≃+ ℤ / D ℤ`. -/
def hiddenDependenceQuotientEquiv (D : ℕ) :
    ((Fin 2 → ℤ) ⧸
      (LinearMap.range (Matrix.mulVecLin (hiddenDependenceMatrix (D : ℤ)))).toAddSubgroup) ≃+
      ZMod D :=
  (QuotientAddGroup.quotientAddEquivOfEq (diffZModHom_ker_eq_range D).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (diffZModHom D) (diffZModHom_surjective D))

private lemma zmod_kernel_iff {p : ℕ} (D : ZMod p) (v : Fin 2 → ZMod p) :
    (hiddenDependenceMatrix D).mulVec v = 0 ↔ v 0 = -v 1 ∧ D * v 1 = 0 := by
  constructor
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    obtain ⟨m0, m1⟩ := hiddenDependence_mulVec_apply D v
    rw [m0] at h0
    rw [m1] at h1
    simp only [Pi.zero_apply] at h0 h1
    have hv0 : v 0 = -v 1 := eq_neg_of_add_eq_zero_left h0
    refine ⟨hv0, ?_⟩
    rw [hv0] at h1
    linear_combination h1
  · rintro ⟨hv0, hD⟩
    ext i
    obtain ⟨m0, m1⟩ := hiddenDependence_mulVec_apply D v
    fin_cases i
    · simp [m0, hv0]
    · simp [m1, hv0]
      linear_combination hD

/-- Over any prime field `𝔽_p`, `|ker H_D(𝔽_p)|` jumps from `1` to `p` precisely when `p ∣ D`. -/
theorem card_ker_hiddenDependence_zmod (p : ℕ) [Fact p.Prime] (D : ℤ) :
    Fintype.card {v : Fin 2 → ZMod p // (hiddenDependenceMatrix (D : ZMod p)).mulVec v = 0} =
      if (p : ℤ) ∣ D then p else 1 := by
  by_cases hdiv : (p : ℤ) ∣ D
  · simp only [hdiv, ↓reduceIte]
    have hD0 : (D : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hdiv
    let e : {v : Fin 2 → ZMod p // (hiddenDependenceMatrix (D : ZMod p)).mulVec v = 0} ≃ ZMod p :=
      { toFun := fun v => v.1 1
        invFun := fun t => ⟨![-t, t], (zmod_kernel_iff (D : ZMod p) ![-t, t]).mpr
          ⟨by simp, by simp [hD0]⟩⟩
        left_inv := fun ⟨v, hv⟩ => by
          have hv' := (zmod_kernel_iff (D : ZMod p) v).mp hv
          ext i
          fin_cases i
          · simp [hv'.1]
          · simp
        right_inv := fun t => by simp }
    rw [Fintype.card_congr e, ZMod.card]
  · simp only [hdiv, ↓reduceIte]
    have hDne : (D : ZMod p) ≠ 0 := by
      intro h0
      exact hdiv ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h0)
    let e : {v : Fin 2 → ZMod p // (hiddenDependenceMatrix (D : ZMod p)).mulVec v = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun ⟨v, hv⟩ => by
          have hv' := (zmod_kernel_iff (D : ZMod p) v).mp hv
          have hv1 : v 1 = 0 := (mul_eq_zero.mp hv'.2).resolve_left hDne
          have hv0 : v 0 = 0 := by rw [hv'.1, hv1, neg_zero]
          ext i
          fin_cases i
          · exact hv0.symm
          · exact hv1.symm
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_unit]

/-! ## Section 3: Doubled Tensor Words, Clifford Quotient Collapse & `no_clifford_readout` -/

/-- Standard Euclidean quadratic form `Q(x) = x₀² + x₁²` on `ℚ²`. -/
def planeQuadForm : QuadraticForm ℚ (Fin 2 → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ (![1, 1] : Fin 2 → ℚ)

/-- Orthonormal basis vectors `e₀ = ![1, 0]` (`false`) and `e₁ = ![0, 1]` (`true`) of `ℚ²`. -/
def planeBasis (b : Bool) : Fin 2 → ℚ :=
  if b then ![0, 1] else ![1, 0]

/-- Both `e₀` and `e₁` satisfy `Q(e_i) = 1`. -/
theorem planeQuadForm_planeBasis (b : Bool) : planeQuadForm (planeBasis b) = 1 := by
  cases b <;>
    simp [planeQuadForm, planeBasis, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]

/-- Recursive doubled word `e_{b₁}² ⋯ e_{b_n}²` in `TensorAlgebra ℚ (Fin 2 → ℚ)`. -/
def doubledWordList : List Bool → TensorAlgebra ℚ (Fin 2 → ℚ)
  | [] => 1
  | b :: bs =>
    TensorAlgebra.ι ℚ (planeBasis b) * TensorAlgebra.ι ℚ (planeBasis b) * doubledWordList bs

/-- Doubled tensor word `T(w) = e_{w₀}e_{w₀} ⋯ e_{w_{n-1}}e_{w_{n-1}}` associated to `w : Fin n → Bool`. -/
def doubledTensorWord {n : ℕ} (w : Fin n → Bool) : TensorAlgebra ℚ (Fin 2 → ℚ) :=
  doubledWordList (List.ofFn w)

private def listDouble (bs : List Bool) : List Bool :=
  bs.flatMap fun b => [b, b]

private lemma listDouble_injective : Function.Injective listDouble := by
  intro bs₁ bs₂ h
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons b₂ ts₂ => simp [listDouble] at h
  | cons b₁ ts₁ ih =>
    cases bs₂ with
    | nil => simp [listDouble] at h
    | cons b₂ ts₂ =>
      simp only [listDouble, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2.2)

private def tensorToWordAlg :
    (Fin 2 → ℚ) →ₗ[ℚ] MonoidAlgebra ℚ (FreeMonoid Bool) where
  toFun v :=
    v 0 • MonoidAlgebra.single (FreeMonoid.of false) 1 +
      v 1 • MonoidAlgebra.single (FreeMonoid.of true) 1
  map_add' u v := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

private lemma tensorToWordAlg_basis (b : Bool) :
    tensorToWordAlg (planeBasis b) = MonoidAlgebra.single (FreeMonoid.of b) 1 := by
  cases b <;> simp [tensorToWordAlg, planeBasis]

private lemma lift_doubledWordList (bs : List Bool) :
    TensorAlgebra.lift ℚ tensorToWordAlg (doubledWordList bs) =
      MonoidAlgebra.single (FreeMonoid.ofList (listDouble bs)) (1 : ℚ) := by
  induction bs with
  | nil =>
    simp [doubledWordList, listDouble, MonoidAlgebra.one_def]
  | cons b ts ih =>
    simp only [doubledWordList, map_mul, TensorAlgebra.lift_ι_apply, tensorToWordAlg_basis, ih,
      MonoidAlgebra.single_mul_single, mul_one, listDouble, List.flatMap_cons]
    rfl

/-- All `2^n` doubled tensor words `T(w)` are linearly independent over `ℚ` in `TensorAlgebra ℚ (Fin 2 → ℚ)`. -/
theorem doubledTensorWord_linearIndependent (n : ℕ) :
    LinearIndependent ℚ (@doubledTensorWord n) := by
  let L : TensorAlgebra ℚ (Fin 2 → ℚ) →ₗ[ℚ] MonoidAlgebra ℚ (FreeMonoid Bool) :=
    (TensorAlgebra.lift ℚ tensorToWordAlg).toLinearMap
  let toCoeffL : MonoidAlgebra ℚ (FreeMonoid Bool) →ₗ[ℚ] (FreeMonoid Bool →₀ ℚ) :=
    { toFun := MonoidAlgebra.coeff
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomp :
      (toCoeffL.comp L) ∘ (@doubledTensorWord n) =
        fun w : Fin n → Bool =>
          Finsupp.single (FreeMonoid.ofList (listDouble (List.ofFn w))) (1 : ℚ) := by
    funext w
    exact congrArg MonoidAlgebra.coeff (lift_doubledWordList (List.ofFn w))
  have hinj : Function.Injective (fun w : Fin n → Bool =>
      FreeMonoid.ofList (listDouble (List.ofFn w))) := by
    intro w₁ w₂ h
    have h' : listDouble (List.ofFn w₁) = listDouble (List.ofFn w₂) := congrArg FreeMonoid.toList h
    exact List.ofFn_injective (listDouble_injective h')
  have hsingle :
      LinearIndependent ℚ (fun w : Fin n → Bool =>
        Finsupp.single (FreeMonoid.ofList (listDouble (List.ofFn w))) (1 : ℚ)) :=
    (Finsupp.linearIndependent_single_one ℚ (FreeMonoid Bool)).comp _ hinj
  rw [← hcomp] at hsingle
  exact hsingle.of_comp (toCoeffL.comp L)

/-- Canonical algebra quotient `TensorAlgebra ℚ (Fin 2 → ℚ) →ₐ[ℚ] CliffordAlgebra planeQuadForm`. -/
def cliffordLift : TensorAlgebra ℚ (Fin 2 → ℚ) →ₐ[ℚ] CliffordAlgebra planeQuadForm :=
  TensorAlgebra.lift ℚ (CliffordAlgebra.ι planeQuadForm)

/-- Every doubled tensor word `T(w)` collapses to `1` in the Clifford algebra. -/
theorem cliffordLift_doubledTensorWord {n : ℕ} (w : Fin n → Bool) :
    cliffordLift (doubledTensorWord w) = 1 := by
  have hlist : ∀ bs : List Bool, cliffordLift (doubledWordList bs) = 1 := by
    intro bs
    induction bs with
    | nil => simp [doubledWordList]
    | cons b ts ih =>
      simp only [doubledWordList, cliffordLift, map_mul, TensorAlgebra.lift_ι_apply]
      rw [CliffordAlgebra.ι_sq_scalar, planeQuadForm_planeBasis, map_one, one_mul]
      exact ih
  exact hlist (List.ofFn w)

/-- Swapping the two Clifford generators flips the sign: `ι e₀ * ι e₁ = -(ι e₁ * ι e₀)`. -/
theorem clifford_generators_anticommute :
    CliffordAlgebra.ι planeQuadForm (planeBasis false) *
        CliffordAlgebra.ι planeQuadForm (planeBasis true) =
      -(CliffordAlgebra.ι planeQuadForm (planeBasis true) *
          CliffordAlgebra.ι planeQuadForm (planeBasis false)) := by
  have hsum :
      planeQuadForm (planeBasis false + planeBasis true) = 2 := by
    simp [planeQuadForm, planeBasis, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
    norm_num
  have hsq :
      (CliffordAlgebra.ι planeQuadForm (planeBasis false) +
          CliffordAlgebra.ι planeQuadForm (planeBasis true)) *
        (CliffordAlgebra.ι planeQuadForm (planeBasis false) +
          CliffordAlgebra.ι planeQuadForm (planeBasis true)) =
        (2 : CliffordAlgebra planeQuadForm) := by
    rw [← map_add, CliffordAlgebra.ι_sq_scalar, hsum, map_ofNat]
  have hexpand :
      (CliffordAlgebra.ι planeQuadForm (planeBasis false) +
          CliffordAlgebra.ι planeQuadForm (planeBasis true)) *
        (CliffordAlgebra.ι planeQuadForm (planeBasis false) +
          CliffordAlgebra.ι planeQuadForm (planeBasis true)) =
        1 + CliffordAlgebra.ι planeQuadForm (planeBasis false) *
              CliffordAlgebra.ι planeQuadForm (planeBasis true) +
          CliffordAlgebra.ι planeQuadForm (planeBasis true) *
              CliffordAlgebra.ι planeQuadForm (planeBasis false) + 1 := by
    rw [add_mul, mul_add, mul_add, CliffordAlgebra.ι_sq_scalar, planeQuadForm_planeBasis false,
      CliffordAlgebra.ι_sq_scalar, planeQuadForm_planeBasis true, map_one]
    abel
  rw [hexpand] at hsq
  have hzero :
      CliffordAlgebra.ι planeQuadForm (planeBasis false) *
          CliffordAlgebra.ι planeQuadForm (planeBasis true) +
        CliffordAlgebra.ι planeQuadForm (planeBasis true) *
          CliffordAlgebra.ι planeQuadForm (planeBasis false) = 0 := by
    have h2 : (1 : CliffordAlgebra planeQuadForm) + 1 = 2 := one_add_one_eq_two
    calc CliffordAlgebra.ι planeQuadForm (planeBasis false) *
            CliffordAlgebra.ι planeQuadForm (planeBasis true) +
          CliffordAlgebra.ι planeQuadForm (planeBasis true) *
            CliffordAlgebra.ι planeQuadForm (planeBasis false)
        = (1 + CliffordAlgebra.ι planeQuadForm (planeBasis false) *
              CliffordAlgebra.ι planeQuadForm (planeBasis true) +
            CliffordAlgebra.ι planeQuadForm (planeBasis true) *
              CliffordAlgebra.ι planeQuadForm (planeBasis false) + 1) -
            ((1 : CliffordAlgebra planeQuadForm) + 1) := by abel
      _ = (2 : CliffordAlgebra planeQuadForm) - 2 := by rw [hsq, h2]
      _ = 0 := sub_self _
  exact eq_neg_of_add_eq_zero_left hzero

/-- Encoding-specific readout obstruction: at positive depth `n > 0`, no function on
`CliffordAlgebra planeQuadForm` can recover `|ker H_{a(w)}(𝔽₃)|` from `cliffordLift (doubledTensorWord w)`. -/
theorem no_clifford_readout {n : ℕ} (hn : 0 < n) :
    ¬ ∃ f : CliffordAlgebra planeQuadForm → ℕ,
      ∀ w : Fin n → Bool,
        f (cliffordLift (doubledTensorWord w)) =
          Fintype.card
            {v : Fin 2 → ZMod 3 // (hiddenDependenceMatrix (cantorNumerator w : ZMod 3)).mulVec v = 0} := by
  rintro ⟨f, hf⟩
  let w₀ : Fin n → Bool := fun _ => false
  let w₁ : Fin n → Bool := fun _ => true
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h0 : f 1 = 3 := by
    have h := hf w₀
    have hc := card_ker_hiddenDependence_zmod 3 (cantorNumerator w₀ : ℤ)
    rw [Int.cast_natCast] at hc
    rw [cliffordLift_doubledTensorWord, hc] at h
    have hdvd : (3 : ℤ) ∣ (cantorNumerator w₀ : ℤ) := by
      exact_mod_cast (cantorNumerator_dvd_three_iff hn w₀).mpr rfl
    split_ifs at h with hbad
    · exact h
    · exact absurd hdvd hbad
  have h1 : f 1 = 1 := by
    have h := hf w₁
    have hc := card_ker_hiddenDependence_zmod 3 (cantorNumerator w₁ : ℤ)
    rw [Int.cast_natCast] at hc
    rw [cliffordLift_doubledTensorWord, hc] at h
    have hndvd : ¬ (3 : ℤ) ∣ (cantorNumerator w₁ : ℤ) := by
      intro hd
      have hd_nat : 3 ∣ cantorNumerator w₁ := Int.ofNat_dvd.mp hd
      have hfalse := (cantorNumerator_dvd_three_iff hn w₁).mp hd_nat
      simp [w₁] at hfalse
    split_ifs at h with hbad
    · exact absurd hbad hndvd
    · exact h
  omega

/-! ## Section 4: Finite-Set Grothendieck Fiber Identity (`InfoGeometry.Algebra.Grothendieck`) -/

/-- Total fiber cardinality across all `2^n` Cantor addresses at positive depth `n > 0` equals `2 * 2^n`. -/
theorem sum_cantor_kernel_card {n : ℕ} (hn : 0 < n) :
    ∑ w : Fin n → Bool,
      Fintype.card
        {v : Fin 2 → ZMod 3 // (hiddenDependenceMatrix (cantorNumerator w : ZMod 3)).mulVec v = 0} =
      2 * 2 ^ n := by
  cases n with
  | zero => cases hn
  | succ m =>
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    let splitEquiv : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun ⟨b, t⟩ => Fin.cons b t
        left_inv := fun w => by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b, t⟩ => rfl }
    rw [Fintype.sum_equiv splitEquiv _
      (fun p : Bool × (Fin m → Bool) =>
        Fintype.card
          {v : Fin 2 → ZMod 3 //
            (hiddenDependenceMatrix (cantorNumerator (Fin.cons p.1 p.2) : ZMod 3)).mulVec v = 0})
      (fun w => by
        have hw : Fin.cons (splitEquiv w).1 (splitEquiv w).2 = w := splitEquiv.left_inv w
        rw [hw])]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hsum :
        ∀ t : Fin m → Bool,
          Fintype.card
              {v : Fin 2 → ZMod 3 //
                (hiddenDependenceMatrix (cantorNumerator (Fin.cons true t) : ZMod 3)).mulVec v = 0} +
            Fintype.card
              {v : Fin 2 → ZMod 3 //
                (hiddenDependenceMatrix (cantorNumerator (Fin.cons false t) : ZMod 3)).mulVec v = 0} = 4 := by
      intro t
      have hcT := card_ker_hiddenDependence_zmod 3 (cantorNumerator (Fin.cons true t) : ℤ)
      have hcF := card_ker_hiddenDependence_zmod 3 (cantorNumerator (Fin.cons false t) : ℤ)
      rw [Int.cast_natCast] at hcT hcF
      rw [hcT, hcF]
      have ht_ndvd : ¬ (3 : ℤ) ∣ (cantorNumerator (Fin.cons true t) : ℤ) := by
        intro hd
        have hnat : 3 ∣ cantorNumerator (Fin.cons true t) := Int.ofNat_dvd.mp hd
        have hfalse := (cantorNumerator_dvd_three_iff hn (Fin.cons true t)).mp hnat
        change (Fin.cons true t : Fin (m + 1) → Bool) 0 = false at hfalse
        simp at hfalse
      have hf_dvd : (3 : ℤ) ∣ (cantorNumerator (Fin.cons false t) : ℤ) := by
        exact_mod_cast (cantorNumerator_dvd_three_iff hn (Fin.cons false t)).mpr rfl
      split_ifs
      · contradiction
      · contradiction
      · ring
      · contradiction
    rw [← Finset.sum_add_distrib]
    simp_rw [hsum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ring

/-- Grothendieck identity `[E_n] - [A_n] = [A_n]` in the repository's universal
`Grothendieck ℕ` (`InfoGeometry.Algebra.Grothendieck`) at positive depth. -/
theorem grothendieck_cantor_fiber_identity {n : ℕ} (hn : 0 < n) :
    grothendieckMap ℕ
        (∑ w : Fin n → Bool,
          Fintype.card
            {v : Fin 2 → ZMod 3 // (hiddenDependenceMatrix (cantorNumerator w : ZMod 3)).mulVec v = 0}) -
      grothendieckMap ℕ (2 ^ n) =
      grothendieckMap ℕ (2 ^ n) := by
  rw [sum_cantor_kernel_card hn, two_mul, map_add, add_sub_cancel_right]

/-! ## Section 5: Field-Independent Indicator-Matrix Rank `rank_K M_f = |im f|` -/

/-- Indicator matrix `(M_f)_{a, b} = 1_{f(a) = b}` keeping values `b : β` as distinct column labels. -/
def indicatorMatrix (K : Type*) [Semiring K] {α β : Type*} [DecidableEq β] (f : α → β) :
    Matrix α β K :=
  Matrix.of fun a b => if f a = b then 1 else 0

/-- Action of `indicatorMatrix K f` on any vector `v : β → K`: `(M_f v)(a) = v(f(a))`. -/
theorem indicatorMatrix_mulVec (K : Type*) [Semiring K] {α β : Type*} [Fintype β] [DecidableEq β]
    (f : α → β) (v : β → K) (a : α) :
    (indicatorMatrix K f).mulVec v a = v (f a) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [indicatorMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    eq_comm (a := f a)]
  rw [Finset.sum_ite_eq']
  simp

/-- Field-independent rank theorem: for any finite observation `f : α → β` and any field `K`,
`rank_K(M_f) = |im f|`. -/
theorem rank_indicatorMatrix (K : Type*) [Field K] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) :
    (indicatorMatrix K f).rank = (Finset.univ.image f).card := by
  let S : Finset β := Finset.univ.image f
  let e : (↥S → K) ≃ₗ[K] LinearMap.range (Matrix.mulVecLin (indicatorMatrix K f)) :=
    { toFun := fun g =>
        ⟨fun a => g ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩,
          ⟨fun b => if hb : b ∈ S then g ⟨b, hb⟩ else 0, by
            ext a
            rw [Matrix.mulVecLin_apply, indicatorMatrix_mulVec]
            split_ifs with h
            · rfl
            · exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ a)) h⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y b =>
        y.1 (Classical.choose (Finset.mem_image.mp b.2))
      left_inv := fun g => by
        ext ⟨b, hb⟩
        have hspec : f (Classical.choose (Finset.mem_image.mp hb)) = b :=
          (Classical.choose_spec (Finset.mem_image.mp hb)).2
        dsimp
        exact congrArg g (Subtype.ext hspec)
      right_inv := fun ⟨y, v, hv⟩ => by
        ext a
        have hv' : (fun x => v (f x)) = y := by
          ext x
          rw [← indicatorMatrix_mulVec K f v x, ← Matrix.mulVecLin_apply, hv]
        have hspec :
            f (Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ a)))) =
              f a :=
          (Classical.choose_spec
            (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ a)))).2
        have hya : v (f a) = y a := congrFun hv' a
        have hyc :
            v (f (Classical.choose (Finset.mem_image.mp
              (Finset.mem_image_of_mem f (Finset.mem_univ a))))) =
              y (Classical.choose (Finset.mem_image.mp
                (Finset.mem_image_of_mem f (Finset.mem_univ a)))) :=
          congrFun hv' _
        dsimp
        rw [← hyc, ← hya, hspec] }
  rw [Matrix.rank, ← LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]

end InfoGeometry.Cantor.CantorCliffordLatticeRankBridge
