/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornMaxwellSourceDifferentialBridge

/-!
# Dual Maxwell continuity and the chiral exchange boundary

This owner uses the existing real `DifferentialCarrier` and `MaxwellSource`.
It extends the potential-specific continuity theorem to arbitrary electric
and magnetic vectors, then applies the same argument to the dual pair
`(B, -E)`. Both source continuities follow from the four external Maxwell
equations and commuting time/spatial derivatives.

The normalized right/left source combinations are a real change of source
coordinates. Their exchange equations are equivalent to conservation of the
vector source and twice the exchange rate in the axial continuity defect.
Under the unmodified dual Maxwell equations that rate must be zero.

This algebraic differential carrier has not been instantiated with smooth
spacetime fields here. No Clifford/component differential equivalence,
fermionic mass coupling, anomaly, entropy action, or constitutive law is
postulated or inferred by this file.
-/

namespace InfoGeometry.Canonical.ZornDualMaxwellContinuity

open InfoGeometry.Algebra
open InfoGeometry.Canonical.ZornFiniteVectorCalculus
open InfoGeometry.Canonical.ZornPotentialDifferentialReadout
open InfoGeometry.Canonical.ZornMaxwellComponentReadout
open InfoGeometry.Canonical.ZornMaxwellDifferentialBridge
open InfoGeometry.Canonical.ZornMaxwellSourceReadout
open InfoGeometry.Canonical.ZornMaxwellSourceDifferentialBridge

local notation "Vec3" => ZornVec3 ℝ

private theorem additive_zero (f : ℝ → ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hadd 0 0
  simp only [zero_add] at h
  linarith

private theorem additive_neg (f : ℝ → ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y) (x : ℝ) :
    f (-x) = -f x := by
  have h := hadd x (-x)
  rw [add_neg_cancel, additive_zero f hadd] at h
  linarith

private theorem additive_div_two (f : ℝ → ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y) (x : ℝ) :
    f (x / 2) = f x / 2 := by
  have h := hadd (x / 2) (x / 2)
  have hx : x / 2 + x / 2 = x := by ring
  rw [hx] at h
  linarith

/-- The old explicit time-negation premise follows from time additivity. -/
theorem timeDerivative_neg (D : DifferentialCarrier (R := ℝ)) (x : ℝ) :
    D.timeDerivative (-x) = -D.timeDerivative x :=
  additive_neg D.timeDerivative D.time_add x

theorem timeDerivative_sub (D : DifferentialCarrier (R := ℝ)) (x y : ℝ) :
    D.timeDerivative (x - y) = D.timeDerivative x - D.timeDerivative y := by
  rw [sub_eq_add_neg, D.time_add, timeDerivative_neg, sub_eq_add_neg]

theorem timeDerivative_div_two (D : DifferentialCarrier (R := ℝ)) (x : ℝ) :
    D.timeDerivative (x / 2) = D.timeDerivative x / 2 :=
  additive_div_two D.timeDerivative D.time_add x

theorem spatialDerivative_sub (D : DifferentialCarrier (R := ℝ))
    (i : Fin 3) (x y : ℝ) :
    D.spatialDerivative i (x - y) =
      D.spatialDerivative i x - D.spatialDerivative i y := by
  rw [sub_eq_add_neg, D.spatial_add, D.spatial_neg, sub_eq_add_neg]

theorem spatialDerivative_div_two (D : DifferentialCarrier (R := ℝ))
    (i : Fin 3) (x : ℝ) :
    D.spatialDerivative i (x / 2) = D.spatialDerivative i x / 2 :=
  additive_div_two (D.spatialDerivative i) (D.spatial_add i) x

theorem divergence_add (D : DifferentialCarrier (R := ℝ)) (u v : Vec3) :
    divergence D (fun i => u i + v i) = divergence D u + divergence D v := by
  simp [divergence, D.spatial_add, Finset.sum_add_distrib]

theorem divergence_sub (D : DifferentialCarrier (R := ℝ)) (u v : Vec3) :
    divergence D (fun i => u i - v i) = divergence D u - divergence D v := by
  simp [divergence, spatialDerivative_sub, Finset.sum_sub_distrib]

theorem divergence_div_two (D : DifferentialCarrier (R := ℝ)) (v : Vec3) :
    divergence D (fun i => v i / 2) = divergence D v / 2 := by
  simp [divergence, spatialDerivative_div_two, Finset.sum_div]

theorem curl_neg (D : DifferentialCarrier (R := ℝ)) (v : Vec3) :
    curl D (fun i => -v i) = fun i => -curl D v i := by
  funext i
  fin_cases i <;> simp [curl, D.spatial_neg] <;> ring

/-- The actual continuity residual of an existing external source. -/
def continuityDefect (D : DifferentialCarrier (R := ℝ)) (S : MaxwellSource) : ℝ :=
  D.timeDerivative S.rho + divergence D S.current

/-- Gauss and Ampère imply continuity without requiring a chosen potential. -/
theorem conservation_of_gauss_ampere
    (D : DifferentialCarrier (R := ℝ))
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (E B : Vec3) (S : MaxwellSource)
    (hgauss : divergence D E = S.rho)
    (hampere : ∀ i, curl D B i - D.timeDerivative (E i) = S.current i) :
    continuityDefect D S = 0 := by
  have hcurrent : S.current = fun i =>
      curl D B i - D.timeDerivative (E i) := by
    funext i
    exact (hampere i).symm
  rw [continuityDefect, ← hgauss,
    time_divergence_commute D (timeDerivative_neg D) hcomm E,
    hcurrent, divergence_sub, divergence_curl]
  ring

/-- The unmodified dual system conserves both external sources. -/
theorem dualSource_conservation
    (D : DifferentialCarrier (R := ℝ))
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (E B : Vec3) (V A : MaxwellSource)
    (hgaussV : divergence D E = V.rho)
    (hampere : ∀ i, curl D B i - D.timeDerivative (E i) = V.current i)
    (hgaussA : divergence D B = A.rho)
    (hfaraday : ∀ i, -curl D E i - D.timeDerivative (B i) = A.current i) :
    continuityDefect D V = 0 ∧ continuityDefect D A = 0 := by
  constructor
  · exact conservation_of_gauss_ampere D hcomm E B V hgaussV hampere
  · apply conservation_of_gauss_ampere D hcomm B (fun i => -E i) A hgaussA
    intro i
    rw [congrFun (curl_neg D E) i]
    exact hfaraday i

/-- Normalized right source in the vector/axial source coordinates. -/
noncomputable def rightSource (V A : MaxwellSource) : MaxwellSource where
  rho := (V.rho + A.rho) / 2
  current := fun i => (V.current i + A.current i) / 2

/-- Normalized left source in the vector/axial source coordinates. -/
noncomputable def leftSource (V A : MaxwellSource) : MaxwellSource where
  rho := (V.rho - A.rho) / 2
  current := fun i => (V.current i - A.current i) / 2

theorem rightSource_add_leftSource (V A : MaxwellSource) :
    (rightSource V A).rho + (leftSource V A).rho = V.rho ∧
      (fun i => (rightSource V A).current i + (leftSource V A).current i) =
        V.current := by
  constructor
  · simp only [rightSource, leftSource]
    ring
  · funext i
    simp only [rightSource, leftSource]
    ring

theorem rightSource_sub_leftSource (V A : MaxwellSource) :
    (rightSource V A).rho - (leftSource V A).rho = A.rho ∧
      (fun i => (rightSource V A).current i - (leftSource V A).current i) =
        A.current := by
  constructor
  · simp only [rightSource, leftSource]
    ring
  · funext i
    simp only [rightSource, leftSource]
    ring

theorem continuityDefect_rightSource
    (D : DifferentialCarrier (R := ℝ)) (V A : MaxwellSource) :
    continuityDefect D (rightSource V A) =
      (continuityDefect D V + continuityDefect D A) / 2 := by
  unfold continuityDefect rightSource
  rw [timeDerivative_div_two, D.time_add, divergence_div_two, divergence_add]
  ring

theorem continuityDefect_leftSource
    (D : DifferentialCarrier (R := ℝ)) (V A : MaxwellSource) :
    continuityDefect D (leftSource V A) =
      (continuityDefect D V - continuityDefect D A) / 2 := by
  unfold continuityDefect leftSource
  rw [timeDerivative_div_two, timeDerivative_sub,
    divergence_div_two, divergence_sub]
  ring

/-- Exact change of balance equations; it does not construct a mixing law. -/
theorem chiralExchange_iff_vector_axial
    (D : DifferentialCarrier (R := ℝ)) (V A : MaxwellSource) (q : ℝ) :
    (continuityDefect D (rightSource V A) = q ∧
      continuityDefect D (leftSource V A) = -q) ↔
        (continuityDefect D V = 0 ∧ continuityDefect D A = 2 * q) := by
  rw [continuityDefect_rightSource, continuityDefect_leftSource]
  constructor
  · rintro ⟨hR, hL⟩
    constructor <;> linarith
  · rintro ⟨hV, hA⟩
    constructor <;> linarith

theorem chiralSource_conservation_of_dual_maxwell
    (D : DifferentialCarrier (R := ℝ))
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (E B : Vec3) (V A : MaxwellSource)
    (hgaussV : divergence D E = V.rho)
    (hampere : ∀ i, curl D B i - D.timeDerivative (E i) = V.current i)
    (hgaussA : divergence D B = A.rho)
    (hfaraday : ∀ i, -curl D E i - D.timeDerivative (B i) = A.current i) :
    continuityDefect D (rightSource V A) = 0 ∧
      continuityDefect D (leftSource V A) = 0 := by
  obtain ⟨hV, hA⟩ :=
    dualSource_conservation D hcomm E B V A hgaussV hampere hgaussA hfaraday
  rw [continuityDefect_rightSource, continuityDefect_leftSource, hV, hA]
  norm_num

/-- Nonzero chiral transfer cannot satisfy this same dual Maxwell system. -/
theorem exchange_eq_zero_of_dual_maxwell
    (D : DifferentialCarrier (R := ℝ))
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (E B : Vec3) (V A : MaxwellSource)
    (hgaussV : divergence D E = V.rho)
    (hampere : ∀ i, curl D B i - D.timeDerivative (E i) = V.current i)
    (hgaussA : divergence D B = A.rho)
    (hfaraday : ∀ i, -curl D E i - D.timeDerivative (B i) = A.current i)
    (q : ℝ) (hexchange : continuityDefect D (rightSource V A) = q) :
    q = 0 := by
  have hR := (chiralSource_conservation_of_dual_maxwell
    D hcomm E B V A hgaussV hampere hgaussA hfaraday).1
  exact hexchange.symm.trans hR

/-- A single potential in this differential carrier supplies no axial magnetic source. -/
theorem axial_source_zero_of_single_potential
    (D : DifferentialCarrier (R := ℝ))
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (scalar : ℝ) (vector : Vec3) (A : MaxwellSource)
    (hgauss : divergence D (magneticReadout (potentialData D scalar vector)) = A.rho)
    (hfaraday : ∀ i,
      -curl D (electricReadout (potentialData D scalar vector)) i -
        D.timeDerivative (magneticReadout (potentialData D scalar vector) i) =
      A.current i) :
    A.rho = 0 ∧ ∀ i, A.current i = 0 := by
  constructor
  · exact hgauss.symm.trans (inducedComponents_divB_zero D scalar vector)
  · intro i
    have hF := inducedComponents_faraday_zero
      D (timeDerivative_neg D) hcomm scalar vector i
    change curl D (electricReadout (potentialData D scalar vector)) i +
      D.timeDerivative (magneticReadout (potentialData D scalar vector) i) = 0 at hF
    linarith [hfaraday i]

end InfoGeometry.Canonical.ZornDualMaxwellContinuity
