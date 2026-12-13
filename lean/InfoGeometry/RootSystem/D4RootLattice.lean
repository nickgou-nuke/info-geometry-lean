import Mathlib.Data.Int.ModEq
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# The integral `D₄` root lattice

This owner is deliberately independent of the older finite triality packets.
It records the standard integral lattice, its four simple roots, the Cartan
Gram matrix, and the corresponding integral reflections.  No assertion about
the discriminant group or `E₈` gluing is made here.
-/

namespace InfoGeometry.RootSystem.D4

abbrev Ambient := Fin 4 → ℤ

instance : DecidableEq Ambient := inferInstanceAs (DecidableEq (Fin 4 → ℤ))

instance : AddCommGroup Ambient := inferInstanceAs (AddCommGroup (Fin 4 → ℤ))

instance : SMul ℤ Ambient := inferInstanceAs (SMul ℤ (Fin 4 → ℤ))

def coordinateSum (x : Ambient) : ℤ := ∑ i, x i

def IsD4 (x : Ambient) : Prop := coordinateSum x % 2 = 0

instance (x : Ambient) : Decidable (IsD4 x) := by
  unfold IsD4 coordinateSum
  infer_instance

theorem zero_mem_D4 : IsD4 (0 : Ambient) := by
  decide

theorem add_mem_D4 {x y : Ambient} (hx : IsD4 x) (hy : IsD4 y) :
    IsD4 (x + y) := by
  change coordinateSum (x + y) % 2 = 0
  rw [show coordinateSum (x + y) = coordinateSum x + coordinateSum y by
    unfold coordinateSum
    change Finset.univ.sum (fun i : Fin 4 => x i + y i) = _
    rw [Finset.sum_add_distrib]]
  rw [Int.add_emod, hx, hy]
  norm_num

theorem neg_mem_D4 {x : Ambient} (hx : IsD4 x) : IsD4 (-x) := by
  change coordinateSum (-x) % 2 = 0
  rw [show coordinateSum (-x) = -coordinateSum x by
    unfold coordinateSum
    change Finset.univ.sum (fun i : Fin 4 => -x i) = _
    rw [Finset.sum_neg_distrib]]
  apply Int.emod_eq_zero_of_dvd
  exact (dvd_neg).2 (Int.dvd_of_emod_eq_zero hx)

def latticeSubgroup : AddSubgroup Ambient where
  carrier := {x | IsD4 x}
  zero_mem' := zero_mem_D4
  add_mem' := add_mem_D4
  neg_mem' := neg_mem_D4

abbrev Lattice := ↥latticeSubgroup

def basisVector (i : Fin 4) : Ambient := fun j => if i = j then 1 else 0

def dot (x y : Ambient) : ℤ := ∑ i, x i * y i

theorem dot_sub_left (x y z : Ambient) :
    dot (x - y) z = dot x z - dot y z := by
  unfold dot
  change (∑ i, (x i - y i) * z i) = _
  rw [show (fun i => (x i - y i) * z i) =
      (fun i => x i * z i - y i * z i) by
    funext i
    ring]
  rw [Finset.sum_sub_distrib]

theorem dot_sub_right (x y z : Ambient) :
    dot x (y - z) = dot x y - dot x z := by
  unfold dot
  change (∑ i, x i * (y i - z i)) = _
  rw [show (fun i => x i * (y i - z i)) =
      (fun i => x i * y i - x i * z i) by
    funext i
    ring]
  rw [Finset.sum_sub_distrib]

theorem dot_smul_left (a : ℤ) (x y : Ambient) :
    dot (a • x) y = a * dot x y := by
  unfold dot
  change (∑ i, (a * x i) * y i) = _
  rw [show (fun i => (a * x i) * y i) =
      (fun i => a * (x i * y i)) by
    funext i
    ring]
  rw [Finset.mul_sum]

theorem dot_smul_right (a : ℤ) (x y : Ambient) :
    dot x (a • y) = a * dot x y := by
  unfold dot
  change (∑ i, x i * (a * y i)) = _
  rw [show (fun i => x i * (a * y i)) =
      (fun i => a * (x i * y i)) by
    funext i
    ring]
  rw [Finset.mul_sum]

def simpleRoot (i : Fin 4) : Ambient :=
  match i with
  | 0 => ![1, -1, 0, 0]
  | 1 => ![0, 1, -1, 0]
  | 2 => ![0, 0, 1, -1]
  | 3 => ![0, 0, 1, 1]

theorem coordinateSum_simpleRoot (i : Fin 4) :
    coordinateSum (simpleRoot i) = if i = 3 then 2 else 0 := by
  fin_cases i <;> simp [simpleRoot, coordinateSum, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]

theorem simpleRoot_mem (i : Fin 4) : IsD4 (simpleRoot i) := by
  change coordinateSum (simpleRoot i) % 2 = 0
  fin_cases i <;>
    norm_num [coordinateSum, simpleRoot, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]

def simpleRootLattice (i : Fin 4) : Lattice :=
  ⟨simpleRoot i, simpleRoot_mem i⟩

def ternaryCoordinate (a : Fin 3) : ℤ := a.1 - 1

def ternaryVector (a : Fin 4 → Fin 3) : Ambient :=
  fun i => ternaryCoordinate (a i)

def rootFinset : Finset Ambient :=
  (Finset.univ.image ternaryVector).filter (fun x => dot x x = 2 ∧ IsD4 x)

theorem rootFinset_card : rootFinset.card = 24 := by
  let idxPairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => p.1 < p.2)
  let dom : Finset ((Fin 4 × Fin 4) × (Bool × Bool)) := idxPairs ×ˢ Finset.univ
  have hdom : dom.card = 24 := by
    have h1 : idxPairs.card = 6 := by decide
    have h2 : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    rw [Finset.card_product, h1, h2]
  rw [← hdom]
  refine (Finset.card_bij
    (fun (q : (Fin 4 × Fin 4) × (Bool × Bool)) _ =>
      (fun k : Fin 4 =>
        if k = q.1.1 then (if q.2.1 then 1 else -1)
        else if k = q.1.2 then (if q.2.2 then 1 else -1)
        else 0 : Ambient))
    ?_ ?_ ?_).symm
  · rintro ⟨⟨i, j⟩, ⟨b1, b2⟩⟩ hq
    have hij : i < j := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
    have hne : i ≠ j := ne_of_lt hij
    let a : Fin 4 → Fin 3 := fun k =>
      if k = i then (if b1 then 2 else 0)
      else if k = j then (if b2 then 2 else 0)
      else 1
    have ha : ternaryVector a = (fun k : Fin 4 =>
        if k = i then (if b1 then 1 else -1)
        else if k = j then (if b2 then 1 else -1)
        else 0) := by
      funext k
      simp only [ternaryVector, ternaryCoordinate, a]
      by_cases hki : k = i
      · subst hki; cases b1 <;> norm_num
      · by_cases hkj : k = j
        · subst hkj; cases b2 <;> simp [hki]
        · simp [hki, hkj]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩, ?_, ?_⟩
    · simp only [dot, Fin.sum_univ_four]
      revert i j b1 b2 hij
      decide
    · change coordinateSum _ % 2 = 0
      simp only [coordinateSum, Fin.sum_univ_four]
      revert i j b1 b2 hij
      decide
  · rintro ⟨⟨i₁, j₁⟩, ⟨b₁, c₁⟩⟩ h₁ ⟨⟨i₂, j₂⟩, ⟨b₂, c₂⟩⟩ h₂ hEq
    have hij₁ : i₁ < j₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
    have hij₂ : i₂ < j₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
    have hne₁ : i₁ ≠ j₁ := ne_of_lt hij₁
    have hne₂ : i₂ ≠ j₂ := ne_of_lt hij₂
    have hset : ({i₁, j₁} : Finset (Fin 4)) = {i₂, j₂} := by
      ext k
      have hk := congrFun hEq k
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · by_cases hk2 : k = i₂
          · exact Or.inl hk2
          · by_cases hkj2 : k = j₂
            · exact Or.inr hkj2
            · exfalso
              cases b₁ <;> simp [hk2, hkj2] at hk
        · by_cases hk2 : k = i₂
          · exact Or.inl hk2
          · by_cases hkj2 : k = j₂
            · exact Or.inr hkj2
            · exfalso
              cases c₁ <;> simp [hne₁.symm, hk2, hkj2] at hk
      · rintro (rfl | rfl)
        · by_cases hk1 : k = i₁
          · exact Or.inl hk1
          · by_cases hkj1 : k = j₁
            · exact Or.inr hkj1
            · exfalso
              cases b₂ <;> simp [hk1, hkj1] at hk
        · by_cases hk1 : k = i₁
          · exact Or.inl hk1
          · by_cases hkj1 : k = j₁
            · exact Or.inr hkj1
            · exfalso
              cases c₂ <;> simp [hne₂.symm, hk1, hkj1] at hk
    have hi_eq : i₁ = i₂ := by
      have hi1_mem : i₁ ∈ ({i₂, j₂} : Finset (Fin 4)) := hset ▸ by simp
      have hi2_mem : i₂ ∈ ({i₁, j₁} : Finset (Fin 4)) := hset.symm ▸ by simp
      rcases Finset.mem_insert.mp hi1_mem with rfl | hi1j2
      · rfl
      · have hij_le : j₂ ≤ i₁ := le_of_eq (Finset.mem_singleton.mp hi1j2).symm
        rcases Finset.mem_insert.mp hi2_mem with h | hi2j1
        · exact h.symm
        · have hji_le : j₁ ≤ i₂ := le_of_eq (Finset.mem_singleton.mp hi2j1).symm
          exact le_antisymm (le_trans hij₁.le hji_le) (le_trans hij₂.le hij_le)
    have hj_eq : j₁ = j₂ := by
      have hj1_mem : j₁ ∈ ({i₂, j₂} : Finset (Fin 4)) := hset ▸ by simp
      rcases Finset.mem_insert.mp hj1_mem with hj1i2 | hj1j2
      · exfalso; subst hi_eq; exact ne_of_gt hij₁ hj1i2
      · exact Finset.mem_singleton.mp hj1j2
    subst hi_eq hj_eq
    have hb_eq : b₁ = b₂ := by
      have hvi := congrFun hEq i₁
      cases b₁ <;> cases b₂ <;> simp at hvi ⊢
    have hc_eq : c₁ = c₂ := by
      have hvj := congrFun hEq j₁
      cases c₁ <;> cases c₂ <;> simp [hne₁.symm] at hvj ⊢
    subst hb_eq hc_eq
    rfl
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx_img, hdot, _⟩
    rcases Finset.mem_image.mp hx_img with ⟨a, _, rfl⟩
    have hsq : ∀ k : Fin 4, ternaryVector a k * ternaryVector a k =
        if ternaryVector a k = 0 then 0 else 1 := by
      intro k
      match ha : a k with
      | 0 => simp [ternaryVector, ternaryCoordinate, ha]
      | 1 => simp [ternaryVector, ternaryCoordinate, ha]
      | 2 => simp [ternaryVector, ternaryCoordinate, ha]
    let supp := Finset.univ.filter (fun k : Fin 4 => ternaryVector a k ≠ 0)
    have hsupp_card : supp.card = 2 := by
      have hsum : dot (ternaryVector a) (ternaryVector a) = (supp.card : ℤ) := by
        unfold dot
        simp_rw [hsq]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      omega
    obtain ⟨u, v, huv, hsupp⟩ := Finset.card_eq_two.mp hsupp_card
    have hpair : ∃ i j : Fin 4, i < j ∧ supp = {i, j} := by
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨u, v, h, hsupp⟩
      · exact ⟨v, u, h, by rw [hsupp, Finset.pair_comm]⟩
    rcases hpair with ⟨i, j, hij, hsupp_ij⟩
    have hi_ne : ternaryVector a i ≠ 0 :=
      (Finset.mem_filter.mp (hsupp_ij ▸ by simp : i ∈ supp)).2
    have hj_ne : ternaryVector a j ≠ 0 :=
      (Finset.mem_filter.mp (hsupp_ij ▸ by simp : j ∈ supp)).2
    have hzero : ∀ k, k ≠ i → k ≠ j → ternaryVector a k = 0 := by
      intro k hki hkj
      by_contra hkne
      have hk_mem : k ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkne⟩
      rw [hsupp_ij] at hk_mem
      simp [hki, hkj] at hk_mem
    refine ⟨((i, j), (decide (ternaryVector a i = 1), decide (ternaryVector a j = 1))), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, Finset.mem_univ _⟩
    · funext k
      by_cases hki : k = i
      · subst hki
        match ha : a k with
        | 0 => simp [ternaryVector, ternaryCoordinate, ha]
        | 1 => exfalso; exact hi_ne (by simp [ternaryVector, ternaryCoordinate, ha])
        | 2 => simp [ternaryVector, ternaryCoordinate, ha]
      · by_cases hkj : k = j
        · subst hkj
          match ha : a k with
          | 0 => simp [hki, ternaryVector, ternaryCoordinate, ha]
          | 1 => exfalso; exact hj_ne (by simp [ternaryVector, ternaryCoordinate, ha])
          | 2 => simp [hki, ternaryVector, ternaryCoordinate, ha]
        · simp [hki, hkj, hzero k hki hkj]

theorem simpleRoot_norm (i : Fin 4) : dot (simpleRoot i) (simpleRoot i) = 2 := by
  fin_cases i <;>
    norm_num [dot, simpleRoot, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]

def cartanMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => dot (simpleRoot i) (simpleRoot j)

theorem cartanMatrix_diagonal (i : Fin 4) : cartanMatrix i i = 2 :=
  simpleRoot_norm i

theorem cartanMatrix_adjacent :
    cartanMatrix 0 1 = -1 ∧ cartanMatrix 1 2 = -1 ∧
      cartanMatrix 1 3 = -1 := by
  norm_num [cartanMatrix, dot, simpleRoot, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]

theorem cartanMatrix_symmetric :
    Matrix.transpose cartanMatrix = cartanMatrix := by
  ext i j
  simp [cartanMatrix, dot, mul_comm]

theorem cartanMatrix_off_diagonal (i j : Fin 4) (h : i ≠ j) :
    cartanMatrix i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [cartanMatrix, dot, simpleRoot, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]

def reflect (i : Fin 4) (x : Ambient) : Ambient :=
  x - (dot x (simpleRoot i)) • simpleRoot i

theorem coordinateSum_reflect_mod (i : Fin 4) (x : Ambient) :
    coordinateSum (reflect i x) % 2 = coordinateSum x % 2 := by
  have hsum : coordinateSum (reflect i x) =
      coordinateSum x - dot x (simpleRoot i) * coordinateSum (simpleRoot i) := by
    unfold coordinateSum reflect
    change Finset.univ.sum
      (fun k : Fin 4 => x k - dot x (simpleRoot i) * simpleRoot i k) = _
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum, Int.sub_emod]
  have hroot : coordinateSum (simpleRoot i) % 2 = 0 := simpleRoot_mem i
  rw [Int.mul_emod, hroot]
  simp

theorem reflect_mem (i : Fin 4) (x : Lattice) :
    IsD4 (reflect i x.1) := by
  change coordinateSum (reflect i x.1) % 2 = 0
  rw [coordinateSum_reflect_mod]
  exact x.property

def reflect_lattice (i : Fin 4) : Lattice → Lattice := fun x =>
  ⟨reflect i x.1, reflect_mem i x⟩

theorem reflect_simpleRoot (i : Fin 4) :
    reflect i (simpleRoot i) = fun j => -simpleRoot i j := by
  unfold reflect
  rw [show dot (simpleRoot i) (simpleRoot i) = 2 by exact simpleRoot_norm i]
  funext j
  change simpleRoot i j - 2 * simpleRoot i j = -simpleRoot i j
  ring

theorem reflect_square (i : Fin 4) (x : Ambient) :
    reflect i (reflect i x) = x := by
  unfold reflect
  have hi : dot (simpleRoot i) (simpleRoot i) = 2 := simpleRoot_norm i
  rw [dot_sub_left, dot_smul_left, hi]
  funext j
  change x j - (dot x (simpleRoot i) * simpleRoot i j) -
      ((dot x (simpleRoot i) -
        dot x (simpleRoot i) * 2) * simpleRoot i j) = x j
  ring

theorem reflect_commute_of_cartan_zero
    (i j : Fin 4) (hij : cartanMatrix i j = 0) (x : Ambient) :
    reflect i (reflect j x) = reflect j (reflect i x) := by
  have hji : cartanMatrix j i = 0 := by
    simpa [cartanMatrix, dot, mul_comm] using hij
  have hij' : dot (simpleRoot i) (simpleRoot j) = 0 := hij
  have hji' : dot (simpleRoot j) (simpleRoot i) = 0 := hji
  unfold reflect
  rw [dot_sub_left, dot_smul_left, dot_sub_left, dot_smul_left,
    hji', hij']
  simp only [mul_zero, sub_zero]
  funext k
  change x k - dot x (simpleRoot j) * simpleRoot j k -
      dot x (simpleRoot i) * simpleRoot i k =
    x k - dot x (simpleRoot i) * simpleRoot i k -
      dot x (simpleRoot j) * simpleRoot j k
  ring

theorem reflect_braid_of_cartan_neg_one
    (i j : Fin 4) (hij : cartanMatrix i j = -1) (x : Ambient) :
    reflect i (reflect j (reflect i x)) =
      reflect j (reflect i (reflect j x)) := by
  have hji : cartanMatrix j i = -1 := by
    simpa [cartanMatrix, dot, mul_comm] using hij
  have hii : dot (simpleRoot i) (simpleRoot i) = 2 := simpleRoot_norm i
  have hjj : dot (simpleRoot j) (simpleRoot j) = 2 := simpleRoot_norm j
  have hij' : dot (simpleRoot i) (simpleRoot j) = -1 := hij
  have hji' : dot (simpleRoot j) (simpleRoot i) = -1 := hji
  unfold reflect
  repeat rw [dot_sub_left, dot_smul_left]
  rw [hii, hjj, hij', hji']
  module

theorem reflect_lattice_square (i : Fin 4) (x : Lattice) :
    reflect_lattice i (reflect_lattice i x) = x := by
  apply Subtype.ext
  exact reflect_square i x.1

theorem reflect_lattice_commute_of_cartan_zero
    (i j : Fin 4) (hij : cartanMatrix i j = 0) (x : Lattice) :
    reflect_lattice i (reflect_lattice j x) =
      reflect_lattice j (reflect_lattice i x) := by
  apply Subtype.ext
  exact reflect_commute_of_cartan_zero i j hij x.1

theorem reflect_lattice_braid_of_cartan_neg_one
    (i j : Fin 4) (hij : cartanMatrix i j = -1) (x : Lattice) :
    reflect_lattice i (reflect_lattice j (reflect_lattice i x)) =
      reflect_lattice j (reflect_lattice i (reflect_lattice j x)) := by
  apply Subtype.ext
  exact reflect_braid_of_cartan_neg_one i j hij x.1

end InfoGeometry.RootSystem.D4
