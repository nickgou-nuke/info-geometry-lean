/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic

namespace InfoGeometry.Nuclear.IsobaricMultipletIMMEAndGarveyKelson

/-!
# Isobaric Multiplet Mass Equation, Garvey–Kelson Relations & Coulomb Displacement

Formalizes the three fundamental isospin-multiplet and nuclear-mass algebraic laws:

1. **`IsobaricMultipletIMME`**:
   - Quadratic Wigner–Weinberg IMME `M(T_z) = a + b T_z + c T_z²` and cubic extension `d T_z³`,
   - Exact recovery of `a, b, c` on an isobaric triplet (`T_z ∈ {-1, 0, +1}`),
   - Triplet Energy Difference `TED = E(-1) + E(+1) - 2 E(0) = 2 c` isolating the isotensor
     coefficient `c` with complete invariance against arbitrary isovector shifts `b ↦ b + δb`,
   - Exact third-difference extraction of the cubic `d` term on `T = 3/2` quartets (`T_z ∈ {±1/2, ±3/2}`).

2. **`GarveyKelsonMassRelation`**:
   - Exact 6-point transverse and longitudinal Garvey–Kelson mass stencils vanishing identically
     whenever nuclear masses decompose as `f_N(N) + f_Z(Z) + f_I(N - Z)` (transverse) or
     `f_N(N) + f_Z(Z) + f_A(N + Z)` (longitudinal).

3. **`CoulombDisplacementEnergy`**:
   - Uniformly charged sphere mirror Coulomb displacement energy `ΔE_C = (3/5) (e² / R) (2 Z - 1)`,
   - Positivity, strict monotonicity in `Z`, and strict anti-monotonicity in radius `R`.
-/

section IsobaricMultipletIMME

/-- Quadratic Isobaric Multiplet Mass Equation (IMME) `a + b * Tz + c * Tz²`. -/
def immeQuad (a b c Tz : ℝ) : ℝ :=
  a + b * Tz + c * Tz ^ 2

/-- Cubic extension of the Isobaric Multiplet Mass Equation `a + b * Tz + c * Tz² + d * Tz³`. -/
def immeCubic (a b c d Tz : ℝ) : ℝ :=
  a + b * Tz + c * Tz ^ 2 + d * Tz ^ 3

/-- Triplet Energy Difference `TED = E(-1) + E(+1) - 2 E(0)`. -/
def tripletTED (E_neg E_zero E_pos : ℝ) : ℝ :=
  E_neg + E_pos - 2 * E_zero

/-- The `T_z = 0` member of a quadratic multiplet yields the scalar coefficient `a`. -/
theorem immeQuad_triplet_a (a b c : ℝ) : immeQuad a b c 0 = a := by
  unfold immeQuad
  ring

/-- Mirror difference `(M(+1) - M(-1)) / 2` isolates the isovector IMME coefficient `b`. -/
theorem immeQuad_triplet_b (a b c : ℝ) :
    (immeQuad a b c 1 - immeQuad a b c (-1)) / 2 = b := by
  unfold immeQuad
  ring

/-- Half the Triplet Energy Difference equals the isotensor IMME coefficient `c`. -/
theorem immeQuad_triplet_c (a b c : ℝ) :
    tripletTED (immeQuad a b c (-1)) (immeQuad a b c 0) (immeQuad a b c 1) / 2 = c := by
  unfold tripletTED immeQuad
  ring

/-- Arbitrary isovector shifts `b ↦ b + δb` cancel identically inside the Triplet Energy Difference. -/
theorem tripletTED_isovector_invariant (a b δb c : ℝ) :
    tripletTED (immeQuad a (b + δb) c (-1)) (immeQuad a (b + δb) c 0)
        (immeQuad a (b + δb) c 1) =
      tripletTED (immeQuad a b c (-1)) (immeQuad a b c 0) (immeQuad a b c 1) := by
  unfold tripletTED immeQuad
  ring

/-- On any `T = 3/2` quartet, the third finite difference vanishes for every quadratic IMME. -/
theorem immeQuad_quartet_third_diff_zero (a b c : ℝ) :
    immeQuad a b c (3 / 2) - 3 * immeQuad a b c (1 / 2) +
      3 * immeQuad a b c (-1 / 2) - immeQuad a b c (-3 / 2) = 0 := by
  unfold immeQuad
  ring

/-- Dividing the `T = 3/2` quartet third finite difference by `6` extracts the cubic IMME coefficient `d`. -/
theorem immeCubic_quartet_extracts_d (a b c d : ℝ) :
    (immeCubic a b c d (3 / 2) - 3 * immeCubic a b c d (1 / 2) +
      3 * immeCubic a b c d (-1 / 2) - immeCubic a b c d (-3 / 2)) / 6 = d := by
  unfold immeCubic
  ring

end IsobaricMultipletIMME

section GarveyKelsonMassRelation

/--
Six-point transverse Garvey–Kelson mass stencil combining three adjacent `N - Z` chains
so that `f_N(N) + f_Z(Z) + f_I(N - Z)` cancels term-by-term.
-/
def garveyKelsonTransverse (M : ℤ → ℤ → ℝ) (N Z : ℤ) : ℝ :=
  M (N + 2) Z - M (N + 1) (Z - 1) + M N (Z - 1) - M N Z + M (N + 1) (Z + 1) - M (N + 2) (Z + 1)

/-- Exact vanishing of the transverse Garvey–Kelson stencil for any separable `f_N(N) + f_Z(Z) + f_I(N - Z)`. -/
theorem garveyKelsonTransverse_vanishes_of_separable (fN fZ fI : ℤ → ℝ) (N Z : ℤ) :
    garveyKelsonTransverse (fun n z => fN n + fZ z + fI (n - z)) N Z = 0 := by
  have h1 : (N + 1 : ℤ) - (Z - 1) = (N + 2) - Z := by omega
  have h2 : (N + 1 : ℤ) - (Z + 1) = N - Z := by omega
  have h3 : N - (Z - 1 : ℤ) = (N + 2) - (Z + 1) := by omega
  unfold garveyKelsonTransverse
  dsimp only
  rw [h1, h2, h3]
  ring

/--
Six-point longitudinal Garvey–Kelson mass stencil combining three adjacent isobaric `N + Z` chains
so that `f_N(N) + f_Z(Z) + f_A(N + Z)` cancels term-by-term.
-/
def garveyKelsonLongitudinal (M : ℤ → ℤ → ℝ) (N Z : ℤ) : ℝ :=
  M (N + 2) Z - M (N + 1) (Z + 1) + M N (Z + 1) - M N Z + M (N + 1) (Z - 1) - M (N + 2) (Z - 1)

/-- Exact vanishing of the longitudinal Garvey–Kelson stencil for any separable `f_N(N) + f_Z(Z) + f_A(N + Z)`. -/
theorem garveyKelsonLongitudinal_vanishes_of_separable (fN fZ fA : ℤ → ℝ) (N Z : ℤ) :
    garveyKelsonLongitudinal (fun n z => fN n + fZ z + fA (n + z)) N Z = 0 := by
  have h1 : (N + 1 : ℤ) + (Z + 1) = (N + 2) + Z := by omega
  have h2 : (N + 1 : ℤ) + (Z - 1) = N + Z := by omega
  have h3 : N + (Z + 1 : ℤ) = (N + 2) + (Z - 1) := by omega
  unfold garveyKelsonLongitudinal
  dsimp only
  rw [h1, h2, h3]
  ring

end GarveyKelsonMassRelation

section CoulombDisplacementEnergy

/-- Uniformly charged sphere mirror Coulomb displacement energy `(3/5) * (e² / R) * (2 Z - 1)`. -/
noncomputable def coulombDisplacementEnergy (e2 R Z : ℝ) : ℝ :=
  (3 / 5 : ℝ) * (e2 / R) * (2 * Z - 1)

/-- Coulomb displacement energy is strictly positive whenever `e² > 0`, `R > 0`, and `Z > 1/2`. -/
theorem coulombDisplacementEnergy_pos {e2 R Z : ℝ}
    (he2 : 0 < e2) (hR : 0 < R) (hZ : (1 / 2 : ℝ) < Z) :
    0 < coulombDisplacementEnergy e2 R Z := by
  have h2Z : 0 < 2 * Z - 1 := by linarith [hZ]
  unfold coulombDisplacementEnergy
  exact mul_pos (mul_pos (by norm_num) (div_pos he2 hR)) h2Z

/-- Coulomb displacement energy increases strictly with proton number `Z` at fixed nuclear radius `R`. -/
theorem coulombDisplacementEnergy_strictMono_Z {e2 R Z₁ Z₂ : ℝ}
    (he2 : 0 < e2) (hR : 0 < R) (hZ : Z₁ < Z₂) :
    coulombDisplacementEnergy e2 R Z₁ < coulombDisplacementEnergy e2 R Z₂ := by
  have hpre : 0 < (3 / 5 : ℝ) * (e2 / R) := mul_pos (by norm_num) (div_pos he2 hR)
  have hdiff : 2 * Z₁ - 1 < 2 * Z₂ - 1 := by linarith [hZ]
  unfold coulombDisplacementEnergy
  exact mul_lt_mul_of_pos_left hdiff hpre

/-- Increasing the nuclear charge radius `R₁ < R₂` strictly lowers Coulomb displacement energy. -/
theorem coulombDisplacementEnergy_strictAnti_R {e2 R₁ R₂ Z : ℝ}
    (he2 : 0 < e2) (hZ : (1 / 2 : ℝ) < Z) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    coulombDisplacementEnergy e2 R₂ Z < coulombDisplacementEnergy e2 R₁ Z := by
  have hR₂ : 0 < R₂ := lt_trans hR₁ hR
  have he2R : 0 < e2 / R₁ - e2 / R₂ := by
    have h : e2 / R₁ - e2 / R₂ = e2 * (R₂ - R₁) / (R₁ * R₂) := by
      field_simp [hR₁.ne', hR₂.ne']
    rw [h]
    exact div_pos (mul_pos he2 (sub_pos.mpr hR)) (mul_pos hR₁ hR₂)
  have h2Z : 0 < 2 * Z - 1 := by linarith [hZ]
  have hsub :
      coulombDisplacementEnergy e2 R₁ Z - coulombDisplacementEnergy e2 R₂ Z =
        (3 / 5 : ℝ) * (e2 / R₁ - e2 / R₂) * (2 * Z - 1) := by
    unfold coulombDisplacementEnergy
    ring
  have hpos : 0 < coulombDisplacementEnergy e2 R₁ Z - coulombDisplacementEnergy e2 R₂ Z := by
    rw [hsub]
    exact mul_pos (mul_pos (by norm_num) he2R) h2Z
  linarith

end CoulombDisplacementEnergy

end InfoGeometry.Nuclear.IsobaricMultipletIMMEAndGarveyKelson
