/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Clifford.Cl55SpinorVacuum

/-!
# Cl(5,5) Witt Polarization, Cartan Pure Spinor Vacuum, and Andreev–Majorana Horizon

1. **Witt Split Quadratic Form (`wittQuadraticForm`):**
   On `W × Dual R W`, `Q(w, f) = f w` is a split-signature quadratic form with
   companion bilinear form `B((w₁, f₁), (w₂, f₂)) = f₁ w₂ + f₂ w₁`.
   Specializing `W = Fin 5 → R` gives the `10`-dimensional split space `ℝ⁵ ⊕ (ℝ⁵)*`
   whose Clifford algebra `ClWitt R (Fin 5 → R)` models `Cl(5,5)`.

2. **CAR Sheets (`particleSheet`, `holeSheet`):**
   Both `W × {0}` and `{0} × Dual R W` are totally isotropic (`Q = 0`), their
   Clifford generators square to zero and anticommute within each sheet, and cross
   anticommutation gives `{ι(w, 0), ι(0, f)} = f(w) • 1`.

3. **Cartan Isotropic Theorem (`mem_annihilator_isotropic`, `annihilator_polar_zero`):**
   For any spinor `ψ` in any `ClWitt R W`-module that is scalar-faithful
   (`∀ r, r • ψ = 0 → r = 0`, automatic for `ψ ≠ 0` over a field), its Clifford
   annihilator `{ v | ι v • ψ = 0 }` is a totally isotropic `R`-submodule.

4. **Andreev–Majorana Equator (`majorana_sq_one`, `antiMajorana_sq_neg_one`):**
   When `f w = 1` (the balanced particle–hole Andreev horizon `|u| = |v|`),
   `γ₊ = ι(w, f)` satisfies `γ₊² = 1`, `γ₋ = ι(w, -f)` satisfies `γ₋² = -1`,
   and `{γ₊, γ₋} = 0`.
-/

section WittClifford

variable (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [Module R W]

/-- Companion symmetric bilinear form `B((w₁, f₁), (w₂, f₂)) = f₁ w₂ + f₂ w₁`
    for the split Witt quadratic form. -/
def wittBilin : LinearMap.BilinForm R (W × (W →ₗ[R] R)) where
  toFun p :=
    { toFun := fun q => p.2 q.1 + q.2 p.1
      map_add' := fun q₁ q₂ => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
        abel
      map_smul' := fun r q => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_add] }
  map_add' p₁ p₂ := LinearMap.ext fun q => by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, map_add]
    abel
  map_smul' r p := LinearMap.ext fun q => by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, mul_add]

/-- Split Witt quadratic form `Q(w, f) = f w` on `W × W*`. -/
def wittQuadraticForm : QuadraticForm R (W × (W →ₗ[R] R)) where
  toFun p := p.2 p.1
  toFun_smul r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [mul_assoc]
  exists_companion' := ⟨wittBilin R W, fun p q => by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add, wittBilin,
      LinearMap.coe_mk, AddHom.coe_mk]
    abel⟩

/-- Clifford algebra `Cl(W ⊕ W*)` over the split Witt quadratic form. -/
abbrev ClWitt := CliffordAlgebra (wittQuadraticForm R W)

/-- Canonical `Cl(5,5)` model over `R` on `W = Fin 5 → R`. -/
abbrev Cl55 (R : Type*) [CommRing R] := ClWitt R (Fin 5 → R)

variable {R W}

/-- Particle (creation) sheet `W × {0}` is totally isotropic. -/
theorem particleSheet_isotropic (w : W) :
    wittQuadraticForm R W (w, 0) = 0 := rfl

/-- Hole (annihilation) sheet `{0} × W*` is totally isotropic. -/
theorem holeSheet_isotropic (f : W →ₗ[R] R) :
    wittQuadraticForm R W (0, f) = 0 := map_zero f

/-- Particle sheet generators square to zero (`(c†)² = 0`). -/
theorem particle_sq_zero (w : W) :
    CliffordAlgebra.ι (wittQuadraticForm R W) (w, 0) *
      CliffordAlgebra.ι (wittQuadraticForm R W) (w, 0) = 0 := by
  rw [CliffordAlgebra.ι_sq_scalar, particleSheet_isotropic, map_zero]

/-- Hole sheet generators square to zero (`c² = 0`). -/
theorem hole_sq_zero (f : W →ₗ[R] R) :
    CliffordAlgebra.ι (wittQuadraticForm R W) (0, f) *
      CliffordAlgebra.ι (wittQuadraticForm R W) (0, f) = 0 := by
  rw [CliffordAlgebra.ι_sq_scalar, holeSheet_isotropic, map_zero]

/-- Exact polar pairing `polar Q (w₁, f₁) (w₂, f₂) = f₁ w₂ + f₂ w₁`. -/
theorem wittQuadraticForm_polar (p q : W × (W →ₗ[R] R)) :
    QuadraticMap.polar (wittQuadraticForm R W) p q = p.2 q.1 + q.2 p.1 := by
  unfold QuadraticMap.polar wittQuadraticForm
  simp only [QuadraticMap.coe_mk, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  abel

/-- Canonical anticommutation within the particle sheet: `{c†(w₁), c†(w₂)} = 0`. -/
theorem particle_anticomm (w₁ w₂ : W) :
    CliffordAlgebra.ι (wittQuadraticForm R W) (w₁, 0) *
        CliffordAlgebra.ι (wittQuadraticForm R W) (w₂, 0) +
      CliffordAlgebra.ι (wittQuadraticForm R W) (w₂, 0) *
        CliffordAlgebra.ι (wittQuadraticForm R W) (w₁, 0) = 0 := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap, wittQuadraticForm_polar]
  simp

/-- Canonical anticommutation within the hole sheet: `{c(f₁), c(f₂)} = 0`. -/
theorem hole_anticomm (f₁ f₂ : W →ₗ[R] R) :
    CliffordAlgebra.ι (wittQuadraticForm R W) (0, f₁) *
        CliffordAlgebra.ι (wittQuadraticForm R W) (0, f₂) +
      CliffordAlgebra.ι (wittQuadraticForm R W) (0, f₂) *
        CliffordAlgebra.ι (wittQuadraticForm R W) (0, f₁) = 0 := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap, wittQuadraticForm_polar]
  simp

/-- Cross-sheet CAR anticommutation: `{c†(w), c(f)} = f(w) • 1`. -/
theorem particle_hole_car (w : W) (f : W →ₗ[R] R) :
    CliffordAlgebra.ι (wittQuadraticForm R W) (w, 0) *
        CliffordAlgebra.ι (wittQuadraticForm R W) (0, f) +
      CliffordAlgebra.ι (wittQuadraticForm R W) (0, f) *
        CliffordAlgebra.ι (wittQuadraticForm R W) (w, 0) =
      algebraMap R (ClWitt R W) (f w) := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap, wittQuadraticForm_polar]
  simp

/-- Andreev–Majorana horizon: when `f w = 1` (balanced particle–hole weights `|u| = |v|`),
    `γ₊ = ι(w, f)` satisfies `γ₊² = 1`, `γ₋ = ι(w, -f)` satisfies `γ₋² = -1`,
    and `{γ₊, γ₋} = 0`. -/
theorem majorana_horizon_pair (w : W) (f : W →ₗ[R] R) (hw : f w = 1) :
    let γp := CliffordAlgebra.ι (wittQuadraticForm R W) (w, f)
    let γm := CliffordAlgebra.ι (wittQuadraticForm R W) (w, -f)
    γp * γp = 1 ∧ γm * γm = -1 ∧ γp * γm + γm * γp = 0 := by
  intro γp γm
  refine ⟨?_, ?_, ?_⟩
  · dsimp [γp]
    rw [CliffordAlgebra.ι_sq_scalar]
    change algebraMap R (ClWitt R W) (f w) = 1
    rw [hw, map_one]
  · dsimp [γm]
    rw [CliffordAlgebra.ι_sq_scalar]
    change algebraMap R (ClWitt R W) ((-f) w) = -1
    rw [LinearMap.neg_apply, hw, map_neg, map_one]
  · dsimp [γp, γm]
    rw [CliffordAlgebra.ι_mul_ι_add_swap, wittQuadraticForm_polar]
    simp [add_neg_cancel]

end WittClifford

section CartanSpinorAnnihilator

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable {S : Type*} [AddCommGroup S] [Module R S] [Module (ClWitt R W) S]
  [IsScalarTower R (ClWitt R W) S]

/-- Clifford annihilator `{ v ∈ W × W* | ι(v) • ψ = 0 }` of a spinor `ψ`. -/
def annihilatorSubmodule (ψ : S) : Submodule R (W × (W →ₗ[R] R)) where
  carrier := { v | CliffordAlgebra.ι (wittQuadraticForm R W) v • ψ = 0 }
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, map_add, add_smul] at hu hv ⊢
    rw [hu, hv, zero_add]
  smul_mem' r {v} hv := by
    simp only [Set.mem_ofPred_eq, map_smul] at hv ⊢
    rw [smul_assoc, hv, smul_zero]

/-- **Cartan Isotropic Theorem:**
    For any scalar-faithful spinor `ψ` (`∀ r : R, r • ψ = 0 → r = 0`, automatic for `ψ ≠ 0`
    over a field), every vector in `annihilatorSubmodule ψ` is isotropic (`Q(v) = 0`),
    and any two vectors in `annihilatorSubmodule ψ` are mutually polar-orthogonal. -/
theorem annihilator_totally_isotropic (ψ : S)
    (hfaith : ∀ r : R, r • ψ = 0 → r = 0) :
    (∀ v ∈ annihilatorSubmodule (R := R) (W := W) ψ, wittQuadraticForm R W v = 0) ∧
    (∀ u ∈ annihilatorSubmodule (R := R) (W := W) ψ,
      ∀ v ∈ annihilatorSubmodule (R := R) (W := W) ψ,
        QuadraticMap.polar (wittQuadraticForm R W) u v = 0) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    apply hfaith
    have h1 : CliffordAlgebra.ι (wittQuadraticForm R W) v •
        (CliffordAlgebra.ι (wittQuadraticForm R W) v • ψ) = 0 := by
      rw [hv, smul_zero]
    rw [← mul_smul, CliffordAlgebra.ι_sq_scalar, algebraMap_smul] at h1
    exact h1
  · intro u hu v hv
    apply hfaith
    have huv : (CliffordAlgebra.ι (wittQuadraticForm R W) u *
        CliffordAlgebra.ι (wittQuadraticForm R W) v) • ψ = 0 := by
      rw [mul_smul, hv, smul_zero]
    have hvu : (CliffordAlgebra.ι (wittQuadraticForm R W) v *
        CliffordAlgebra.ι (wittQuadraticForm R W) u) • ψ = 0 := by
      rw [mul_smul, hu, smul_zero]
    have hsum : (CliffordAlgebra.ι (wittQuadraticForm R W) u *
        CliffordAlgebra.ι (wittQuadraticForm R W) v +
        CliffordAlgebra.ι (wittQuadraticForm R W) v *
        CliffordAlgebra.ι (wittQuadraticForm R W) u) • ψ = 0 := by
      rw [add_smul, huv, hvu, zero_add]
    rw [CliffordAlgebra.ι_mul_ι_add_swap, algebraMap_smul] at hsum
    exact hsum

/-- Over a field `𝕜`, any nonzero spinor `ψ ≠ 0` has a totally isotropic Clifford
    annihilator. -/
theorem annihilator_totally_isotropic_field {𝕜 : Type*} [Field 𝕜]
    {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    {S : Type*} [AddCommGroup S] [Module 𝕜 S] [Module (ClWitt 𝕜 W) S]
    [IsScalarTower 𝕜 (ClWitt 𝕜 W) S]
    (ψ : S) (hψ : ψ ≠ 0) :
    (∀ v ∈ annihilatorSubmodule (R := 𝕜) (W := W) ψ, wittQuadraticForm 𝕜 W v = 0) ∧
    (∀ u ∈ annihilatorSubmodule (R := 𝕜) (W := W) ψ,
      ∀ v ∈ annihilatorSubmodule (R := 𝕜) (W := W) ψ,
        QuadraticMap.polar (wittQuadraticForm 𝕜 W) u v = 0) :=
  annihilator_totally_isotropic ψ (fun _ hr => (smul_eq_zero.mp hr).resolve_right hψ)

end CartanSpinorAnnihilator

/-- Constructive `Cl(5,5)` Majorana-horizon witness on `(Fin 5 → ℝ) × (Fin 5 → ℝ)*`. -/
theorem cl55_majorana_witness :
    let w : Fin 5 → ℝ := Pi.single (0 : Fin 5) 1
    let f : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (0 : Fin 5)
    let γp := CliffordAlgebra.ι (wittQuadraticForm ℝ (Fin 5 → ℝ)) (w, f)
    let γm := CliffordAlgebra.ι (wittQuadraticForm ℝ (Fin 5 → ℝ)) (w, -f)
    γp * γp = 1 ∧ γm * γm = -1 ∧ γp * γm + γm * γp = 0 := by
  refine majorana_horizon_pair (Pi.single (0 : Fin 5) (1 : ℝ))
    (LinearMap.proj 0 : (Fin 5 → ℝ) →ₗ[ℝ] ℝ) ?_
  simp

#print axioms particle_sq_zero
#print axioms hole_sq_zero
#print axioms particle_hole_car
#print axioms majorana_horizon_pair
#print axioms annihilator_totally_isotropic
#print axioms annihilator_totally_isotropic_field
#print axioms cl55_majorana_witness

end InfoGeometry.Clifford.Cl55SpinorVacuum
