/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayPuncture
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic

/-!
# Quantum Golay CSS Code [[23, 1, 7]], Orthogonal Dual K⊥ = C, and Logical Symplectic Quotient

Formalizes the punctured cyclic Golay code `C = cyclicSubmodule` (`dim = 12`) and
its even-weight subcode `K = evenCyclicSubmodule` (`dim = 11`), proves `K⊥ = C`,
identifies the single-qubit logical quotient `(C × C) / (K × K) ≃ₗ[F₂] F₂ × F₂`
via parity bits with the nondegenerate binary symplectic form `x z' + z x'`,
proves logical distance `7`, and contrasts with the self-dual `[24, 12, 8]` code.
-/

namespace InfoGeometry.Quantum.GolayLogical

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Combinatorics.GolayPuncture
open scoped BigOperators

set_option autoImplicit false

/-- Punctured cyclic Golay encoder as an `F₂`-linear map. -/
def cyclicEncodeLinear : Message →ₗ[F₂] Word23 where
  toFun := cyclicGolayWord
  map_add' := cyclicGolayWord_add
  map_smul' := cyclicGolayWord_smul

/-- The 12-dimensional punctured cyclic Golay code `C ⊆ Word23`. -/
def cyclicSubmodule : Submodule F₂ Word23 :=
  cyclicEncodeLinear.range

/-- Overall parity functional on 23-bit words. -/
def parityLin : Word23 →ₗ[F₂] F₂ where
  toFun := parityBit
  map_add' := parityBit_add
  map_smul' := parityBit_smul

/-- The 11-dimensional even-weight subcode `K = {v ∈ C | parityBit v = 0}`. -/
def evenCyclicSubmodule : Submodule F₂ Word23 :=
  cyclicSubmodule ⊓ LinearMap.ker parityLin

theorem mem_cyclicSubmodule_iff (v : Word23) :
    v ∈ cyclicSubmodule ↔ v ∈ cyclicCode := by
  constructor
  · rintro ⟨m, rfl⟩
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨m, -, rfl⟩
    exact ⟨m, rfl⟩

theorem mem_evenCyclicSubmodule_iff (v : Word23) :
    v ∈ evenCyclicSubmodule ↔ v ∈ cyclicSubmodule ∧ parityBit v = 0 := by
  rfl

theorem evenCyclicSubmodule_le_cyclicSubmodule :
    evenCyclicSubmodule ≤ cyclicSubmodule :=
  inf_le_left

theorem cyclicEncodeLinear_injective : Function.Injective cyclicEncodeLinear :=
  cyclicGolayWord_injective

theorem finrank_cyclicSubmodule :
    Module.finrank F₂ cyclicSubmodule = 12 := by
  rw [cyclicSubmodule, LinearMap.finrank_range_of_inj cyclicEncodeLinear_injective]
  simp [Message]

theorem puncture_one : puncture (1 : Word24) = (1 : Word23) := by
  ext j; rfl

theorem one_mem_cyclicSubmodule : (1 : Word23) ∈ cyclicSubmodule := by
  rcases one_mem_codeSubmodule with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  change cyclicGolayWord m = 1
  rw [← puncture_encode m, ← puncture_one]
  exact congrArg puncture hm

theorem parityBit_one : parityBit (1 : Word23) = 1 := by
  decide

theorem one_not_mem_evenCyclicSubmodule : (1 : Word23) ∉ evenCyclicSubmodule := by
  intro h
  have hp : parityBit (1 : Word23) = 0 := (mem_evenCyclicSubmodule_iff 1).mp h |>.2
  rw [parityBit_one] at hp
  exact one_ne_zero hp

private def resParity : cyclicSubmodule →ₗ[F₂] F₂ :=
  parityLin.comp cyclicSubmodule.subtype

private theorem resParity_surjective : Function.Surjective resParity := by
  intro a
  refine ⟨a • ⟨1, one_mem_cyclicSubmodule⟩, ?_⟩
  simp [resParity, parityLin, parityBit_smul, parityBit_one]

private theorem ker_resParity :
    LinearMap.ker resParity = evenCyclicSubmodule.comap cyclicSubmodule.subtype := by
  ext ⟨v, hv⟩
  simp [resParity, evenCyclicSubmodule, parityLin]

private def kerResParityEquiv : LinearMap.ker resParity ≃ₗ[F₂] evenCyclicSubmodule where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, evenCyclicSubmodule_le_cyclicSubmodule y.2⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_evenCyclicSubmodule :
    Module.finrank F₂ evenCyclicSubmodule = 11 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker resParity
  have hrange : LinearMap.range resParity = ⊤ :=
    LinearMap.range_eq_top.mpr resParity_surjective
  rw [hrange, finrank_top, Module.finrank_self] at hrk
  have hdom : Module.finrank F₂ cyclicSubmodule = 12 := finrank_cyclicSubmodule
  have hker : Module.finrank F₂ (LinearMap.ker resParity) =
      Module.finrank F₂ evenCyclicSubmodule :=
    kerResParityEquiv.finrank_eq
  omega

/-- Standard binary dot-product bilinear form on `Word23`. -/
def dot23Bilin : LinearMap.BilinForm F₂ Word23 :=
  dotProductBilin F₂ F₂

@[simp]
theorem dot23Bilin_apply (u v : Word23) : dot23Bilin u v = dot u v :=
  rfl

theorem dot23Bilin_isSymm : dot23Bilin.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro u v
  simp only [dot23Bilin_apply, dot]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dot23Bilin_nondegenerate : dot23Bilin.Nondegenerate := by
  constructor
  · intro u hu
    funext i
    simpa [dot23Bilin, dot] using hu (Pi.single i (1 : F₂))
  · intro v hv
    funext i
    simpa [dot23Bilin, dot, mul_comm] using hv (Pi.single i (1 : F₂))

theorem dot_extendEven (u v : Word23) :
    dot (extendEven u) (extendEven v) = dot u v + parityBit u * parityBit v := by
  unfold dot
  have hsplit :
      (∑ i : Fin 24, extendEven u i * extendEven v i) =
        (∑ j : Fin 23, extendEven u j.castSucc * extendEven v j.castSucc) +
          extendEven u ⟨23, by decide⟩ * extendEven v ⟨23, by decide⟩ :=
    Fin.sum_univ_castSucc fun i => extendEven u i * extendEven v i
  have h1 :
      (∑ j : Fin 23, extendEven u j.castSucc * extendEven v j.castSucc) =
        ∑ j : Fin 23, u j * v j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [extendEven, j.isLt]
  have h2 :
      extendEven u ⟨23, by decide⟩ * extendEven v ⟨23, by decide⟩ =
        parityBit u * parityBit v := by
    simp [extendEven]
  rw [hsplit, h1, h2]

theorem dot_cyclic_eq_parity_mul {u v : Word23}
    (hu : u ∈ cyclicSubmodule) (hv : v ∈ cyclicSubmodule) :
    dot u v = parityBit u * parityBit v := by
  rcases hu with ⟨m₁, rfl⟩
  rcases hv with ⟨m₂, rfl⟩
  have hself : dot (encode m₁) (encode m₂) = 0 :=
    self_orthogonal (encode m₁) (Finset.mem_image.mpr ⟨m₁, Finset.mem_univ _, rfl⟩)
      (encode m₂) (Finset.mem_image.mpr ⟨m₂, Finset.mem_univ _, rfl⟩)
  rw [← extendEven_cyclicGolayWord m₁, ← extendEven_cyclicGolayWord m₂, dot_extendEven] at hself
  change dot (cyclicEncodeLinear m₁) (cyclicEncodeLinear m₂) +
    parityBit (cyclicEncodeLinear m₁) * parityBit (cyclicEncodeLinear m₂) = 0 at hself
  have h2 := congrArg (fun x => x + parityBit (cyclicEncodeLinear m₁) * parityBit (cyclicEncodeLinear m₂)) hself
  simpa [add_assoc, F₂_add_self] using h2

theorem cyclicSubmodule_le_orthogonal_even :
    cyclicSubmodule ≤ dot23Bilin.orthogonal evenCyclicSubmodule := by
  intro u hu
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro v hv
  change dot v u = 0
  have hv_cyc : v ∈ cyclicSubmodule := evenCyclicSubmodule_le_cyclicSubmodule hv
  have hv_par : parityBit v = 0 := (mem_evenCyclicSubmodule_iff v).mp hv |>.2
  rw [dot_cyclic_eq_parity_mul hv_cyc hu, hv_par, zero_mul]

theorem evenCyclicSubmodule_orth_eq_cyclicSubmodule :
    dot23Bilin.orthogonal evenCyclicSubmodule = cyclicSubmodule := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq cyclicSubmodule_le_orthogonal_even
  rw [finrank_cyclicSubmodule,
    dot23Bilin.finrank_orthogonal dot23Bilin_nondegenerate evenCyclicSubmodule,
    finrank_evenCyclicSubmodule]
  simp [Word23]

/-- Binary symplectic form on Pauli pairs `(x, z) ∈ Word23 × Word23`. -/
def sympForm (p q : Word23 × Word23) : F₂ :=
  dot p.1 q.2 + dot p.2 q.1

/-- Logical Pauli quotient map `(x, z) ↦ (parityBit x, parityBit z)` on `C × C`. -/
def logicalMap : (cyclicSubmodule × cyclicSubmodule) →ₗ[F₂] F₂ × F₂ where
  toFun p := (parityBit p.1.1, parityBit p.2.1)
  map_add' p q := by
    ext <;> simp [parityBit_add]
  map_smul' a p := by
    ext <;> simp [parityBit_smul]

theorem logicalMap_surjective : Function.Surjective logicalMap := by
  rintro ⟨a, b⟩
  refine ⟨(a • ⟨1, one_mem_cyclicSubmodule⟩, b • ⟨1, one_mem_cyclicSubmodule⟩), ?_⟩
  ext <;> simp [logicalMap, parityBit_smul, parityBit_one]

/-- The even subcode pair inside `C × C`. -/
def evenPairSubmodule : Submodule F₂ (cyclicSubmodule × cyclicSubmodule) :=
  (evenCyclicSubmodule.comap cyclicSubmodule.subtype).prod
    (evenCyclicSubmodule.comap cyclicSubmodule.subtype)

theorem ker_logicalMap : LinearMap.ker logicalMap = evenPairSubmodule := by
  ext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
  simp [logicalMap, evenPairSubmodule, evenCyclicSubmodule, parityLin]

/-- Canonical logical isomorphism `((C × C) ⧸ (K × K)) ≃ₗ[F₂] F₂ × F₂`. -/
noncomputable def logicalQuotientEquiv :
    ((cyclicSubmodule × cyclicSubmodule) ⧸ evenPairSubmodule) ≃ₗ[F₂] F₂ × F₂ :=
  (Submodule.quotEquivOfEq evenPairSubmodule (LinearMap.ker logicalMap) ker_logicalMap.symm).trans
    (LinearMap.quotKerEquivOfSurjective logicalMap logicalMap_surjective)

/-- Single-qubit binary symplectic form on `F₂ × F₂`. -/
def logicalSymp (a b : F₂ × F₂) : F₂ :=
  a.1 * b.2 + a.2 * b.1

theorem sympForm_eq_logicalSymp
    (p q : cyclicSubmodule × cyclicSubmodule) :
    sympForm (p.1.1, p.2.1) (q.1.1, q.2.1) =
      logicalSymp (logicalMap p) (logicalMap q) := by
  simp only [sympForm, logicalSymp, logicalMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dot_cyclic_eq_parity_mul p.1.2 q.2.2, dot_cyclic_eq_parity_mul p.2.2 q.1.2]

theorem sympForm_zero_on_evenCyclic {p q : Word23 × Word23}
    (hp : p.1 ∈ evenCyclicSubmodule ∧ p.2 ∈ evenCyclicSubmodule)
    (hq : q.1 ∈ cyclicSubmodule ∧ q.2 ∈ cyclicSubmodule) :
    sympForm p q = 0 := by
  rw [sympForm,
    dot_cyclic_eq_parity_mul (evenCyclicSubmodule_le_cyclicSubmodule hp.1) hq.2,
    dot_cyclic_eq_parity_mul (evenCyclicSubmodule_le_cyclicSubmodule hp.2) hq.1]
  have h1 : parityBit p.1 = 0 := (mem_evenCyclicSubmodule_iff p.1).mp hp.1 |>.2
  have h2 : parityBit p.2 = 0 := (mem_evenCyclicSubmodule_iff p.2).mp hp.2 |>.2
  rw [h1, h2, zero_mul, zero_mul, add_zero]

theorem logical_distance_seven {v : Word23}
    (hv : v ∈ cyclicSubmodule) (hnot : v ∉ evenCyclicSubmodule) :
    7 ≤ hammingWeight v := by
  have hne : v ≠ 0 := by
    intro h0
    subst h0
    apply hnot
    exact evenCyclicSubmodule.zero_mem
  exact cyclicCode_minWeight v ((mem_cyclicSubmodule_iff v).mp hv) hne

theorem extended_golay_trivial_logical_quotient :
    (codeSubmodule : Submodule F₂ Word24) = dotBilin.orthogonal codeSubmodule :=
  codeSubmodule_selfDual

end InfoGeometry.Quantum.GolayLogical
