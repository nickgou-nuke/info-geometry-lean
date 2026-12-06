/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.SpinorialCore.MixingInvariant
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra

set_option autoImplicit false

noncomputable section

namespace CKMAeonColimit

abbrev Generation := Fin 3

/-- The generation count is the cardinality of the finite generation carrier. -/
def generationCount : ℕ := Fintype.card Generation

def hypercharge_Q_L : ℚ := 1/6
def hypercharge_u_R : ℚ := 2/3
def hypercharge_d_R : ℚ := -1/3
def electricCharge (T3 Y : ℚ) : ℚ := T3 + Y
def upCharge : ℚ := electricCharge (1/2) hypercharge_Q_L
def downCharge : ℚ := electricCharge (-1/2) hypercharge_Q_L

def colorAnomalyPerGeneration : ℚ :=
  2 * hypercharge_Q_L - hypercharge_u_R - hypercharge_d_R
def weakAnomalyPerGeneration : ℚ := 3 * hypercharge_Q_L + (-1/2)
def generationAnomalyTotal : ℚ :=
  generationCount * colorAnomalyPerGeneration +
    generationCount * weakAnomalyPerGeneration

def kronecker (i j : Fin 3) : ℚ := if i = j then 1 else 0
def ckmRowNorm (i : Fin 3) : ℚ := ∑ j : Fin 3, kronecker i j * kronecker i j
def ckmColNorm (j : Fin 3) : ℚ := ∑ i : Fin 3, kronecker i j * kronecker i j
def ckmRowInner (i k : Fin 3) : ℚ := ∑ j : Fin 3, kronecker i j * kronecker k j
def ckmColInner (j l : Fin 3) : ℚ := ∑ i : Fin 3, kronecker i j * kronecker i l

/-- Unmixed reference matrix over the complex scalar field. -/
def ckmMatrix : Matrix (Fin 3) (Fin 3) ℂ := 1

/-- Imaginary part of the conjugated CKM quartet at rows 0, 1 and columns 1, 2. -/
def jarlskog (V : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  InfoGeometry.Canonical.SpinorialCore.Mixing.quartet (V 0 1) (V 0 2) (V 1 1) (V 1 2)

/-- The CP-odd quartet vanishes for the unmixed reference. -/
def jarlskogUnmixedInvariant : ℝ := jarlskog ckmMatrix

/-- Determinant of the unmixed reference matrix. -/
def determinantUnmixedInvariant : ℂ := Matrix.det ckmMatrix

/-- Independent unit phases on every row and column preserve the quartet. -/
theorem jarlskog_rephasing (V : Matrix (Fin 3) (Fin 3) ℂ)
    (r c : Fin 3 → ℂ) (hr : ∀ i, star (r i) * r i = 1)
    (hc : ∀ j, star (c j) * c j = 1) :
    jarlskog (fun i j => r i * V i j * c j) = jarlskog V := by
  exact InfoGeometry.Canonical.SpinorialCore.Mixing.quartet_rephasing
    _ _ _ _ _ _ _ _ (hr 0) (hr 1) (hc 1) (hc 2)

/-- An exact unitary witness has a nonzero CKM quartet. -/
theorem jarlskog_threeFlavorWitness :
    jarlskog InfoGeometry.Canonical.SpinorialCore.Mixing.threeFlavorWitness =
      5184 / 78125 := by
  norm_num [jarlskog, InfoGeometry.Canonical.SpinorialCore.Mixing.quartet,
    InfoGeometry.Canonical.SpinorialCore.Mixing.threeFlavorWitness,
    Complex.mul_re, Complex.mul_im]

/-- Nonvanishing is compatible with exact three-flavour unitarity. -/
theorem exists_unitary_nonzero_jarlskog :
    ∃ V : Matrix (Fin 3) (Fin 3) ℂ, V * V.conjTranspose = 1 ∧ jarlskog V ≠ 0 := by
  refine ⟨InfoGeometry.Canonical.SpinorialCore.Mixing.threeFlavorWitness,
    InfoGeometry.Canonical.SpinorialCore.Mixing.threeFlavorWitness_unitary, ?_⟩
  rw [jarlskog_threeFlavorWitness]
  norm_num

def d2Bidegree (p q : ℕ) : ℕ × Int := (p+2, (q : Int)-1)

/-- The prescribed bidegree shift `(p+2,q-1)` raises the total degree by one. -/
theorem d2Bidegree_totalDegree_shift (p q : ℕ) :
    ((d2Bidegree p q).1 : Int) + (d2Bidegree p q).2 =
      (p : Int) + (q : Int) + 1 := by
  simp [d2Bidegree]
  omega

theorem generationCount_eq_three : generationCount = 3 := by
  decide

theorem upCharge_eq_two_thirds : upCharge = 2 / 3 := by
  norm_num [upCharge, electricCharge, hypercharge_Q_L]

theorem downCharge_eq_neg_one_third : downCharge = -1 / 3 := by
  norm_num [downCharge, electricCharge, hypercharge_Q_L]

theorem colorAnomalyPerGeneration_eq_zero : colorAnomalyPerGeneration = 0 := by
  norm_num [colorAnomalyPerGeneration, hypercharge_Q_L, hypercharge_u_R, hypercharge_d_R]

theorem weakAnomalyPerGeneration_eq_zero : weakAnomalyPerGeneration = 0 := by
  norm_num [weakAnomalyPerGeneration, hypercharge_Q_L]

theorem generationAnomalyTotal_eq_zero : generationAnomalyTotal = 0 := by
  norm_num [generationAnomalyTotal, generationCount, colorAnomalyPerGeneration,
    weakAnomalyPerGeneration, hypercharge_Q_L, hypercharge_u_R, hypercharge_d_R]

theorem ckmRowNorm_eq_one (i : Fin 3) : ckmRowNorm i = 1 := by
  fin_cases i <;> norm_num [ckmRowNorm, kronecker]

theorem ckmColNorm_eq_one (j : Fin 3) : ckmColNorm j = 1 := by
  fin_cases j <;> norm_num [ckmColNorm, kronecker]

theorem ckmRowInner_eq_kronecker (i k : Fin 3) : ckmRowInner i k = kronecker i k := by
  fin_cases i <;> fin_cases k <;> norm_num [ckmRowInner, kronecker]

theorem ckmColInner_eq_kronecker (j l : Fin 3) : ckmColInner j l = kronecker j l := by
  fin_cases j <;> fin_cases l <;> norm_num [ckmColInner, kronecker]

theorem jarlskogUnmixedInvariant_eq_zero : jarlskogUnmixedInvariant = 0 := by
  norm_num [jarlskogUnmixedInvariant, jarlskog, ckmMatrix,
    InfoGeometry.Canonical.SpinorialCore.Mixing.quartet]

theorem determinantUnmixedInvariant_eq_one : determinantUnmixedInvariant = 1 := Matrix.det_one

end CKMAeonColimit

open CKMAeonColimit hiding Generation

abbrev Q := ℚ


def aeonCount : ℕ := 3

def ckmAngleCount : ℕ := 3

def ckmPhaseCount : ℕ := 1

def ckmPhysicalParameterCount : ℕ := ckmAngleCount + ckmPhaseCount


def stablePage : ℕ := 3

def serreResidueRank : ℕ := 8

def smOneGenerationWeylCount : ℕ := 16

def threeGenerationWeylCount : ℕ := generationCount * smOneGenerationWeylCount


def su3Rank : ℕ := 2

def su3RootCount : ℕ := 6

def su3CartanCount : ℕ := 2

def su3GeneratorCount : ℕ := 8

def su2Rank : ℕ := 1

def su2RootCount : ℕ := 2

def su2CartanCount : ℕ := 1

def su2GeneratorCount : ℕ := 3

def u1Rank : ℕ := 1

def smRank : ℕ := su3Rank + su2Rank + u1Rank

def smGeneratorCount : ℕ := su3GeneratorCount + su2GeneratorCount + u1Rank

inductive Cartan where
  | T3_color | T8_color | T3_weak | Y_hypercharge
  deriving DecidableEq, Repr

inductive Flavor where
  | up | charm | top | down | strange | bottom
  deriving DecidableEq, Repr

inductive Generation where
  | g1 | g2 | g3
  deriving DecidableEq, Repr


def upTypeCount : ℕ := 3

def downTypeCount : ℕ := 3

def ckmMatrixEntryCount : ℕ := upTypeCount * downTypeCount


def colorQuadraticCasimirFund : Q := 4/3

def colorQuadraticCasimirAdj : Q := 3

def weakQuadraticCasimirDoublet : Q := 3/4

def weakQuadraticCasimirTriplet : Q := 2


def identityCKM (i j : Fin 3) : Q := if i = j then 1 else 0

/-- Legacy name for the CP-odd quartet; this scalar is not a phase angle. -/
def cpPhaseUnmixedInvariant : ℝ := jarlskog ckmMatrix


def aeonColimitObjectCount : ℕ := 3

def aeonTransitionCount : ℕ := 2

def aeonColimitRank : ℕ := aeonColimitObjectCount * serreResidueRank

def d2Map : ℤ → ℤ := fun _ => 0

lemma d2Map_square (x : ℤ) : d2Map (d2Map x) = 0 := rfl


theorem aeonCount_eq_three : aeonCount = 3 := rfl


theorem ckmAngleCount_eq_three : ckmAngleCount = 3 := rfl


theorem ckmPhaseCount_eq_one : ckmPhaseCount = 1 := rfl


theorem ckmPhysicalParameterCount_eq_four : ckmPhysicalParameterCount = 4 := rfl


theorem upTypeCount_eq_three : upTypeCount = 3 := rfl


theorem downTypeCount_eq_three : downTypeCount = 3 := rfl


theorem ckmMatrixEntryCount_eq_nine : ckmMatrixEntryCount = 9 := rfl


theorem smOneGenerationWeylCount_eq_sixteen : smOneGenerationWeylCount = 16 := rfl


theorem threeGenerationWeylCount_eq_fortyEight : threeGenerationWeylCount = 48 := rfl


theorem su3Rank_eq_two : su3Rank = 2 := rfl


theorem su3RootCount_eq_six : su3RootCount = 6 := rfl


theorem su3CartanCount_eq_two : su3CartanCount = 2 := rfl


theorem su3GeneratorCount_eq_eight : su3GeneratorCount = 8 := rfl


theorem su2Rank_eq_one : su2Rank = 1 := rfl


theorem su2RootCount_eq_two : su2RootCount = 2 := rfl


theorem su2CartanCount_eq_one : su2CartanCount = 1 := rfl


theorem su2GeneratorCount_eq_three : su2GeneratorCount = 3 := rfl


theorem u1Rank_eq_one : u1Rank = 1 := rfl


theorem smRank_eq_four : smRank = 4 := rfl


theorem smGeneratorCount_eq_twelve : smGeneratorCount = 12 := rfl


theorem colorQuadraticCasimirFund_eq_four_thirds : colorQuadraticCasimirFund = 4 / 3 := rfl


theorem colorQuadraticCasimirAdj_eq_three : colorQuadraticCasimirAdj = 3 := rfl


theorem weakQuadraticCasimirDoublet_eq_three_fourths : weakQuadraticCasimirDoublet = 3 / 4 := rfl


theorem weakQuadraticCasimirTriplet_eq_two : weakQuadraticCasimirTriplet = 2 := rfl


theorem identityCKM_eq_kronecker (i j : Fin 3) : identityCKM i j = kronecker i j := rfl


theorem cpPhaseUnmixedInvariant_eq_zero : cpPhaseUnmixedInvariant = 0 := by
  norm_num [cpPhaseUnmixedInvariant, jarlskog, ckmMatrix,
    InfoGeometry.Canonical.SpinorialCore.Mixing.quartet]


theorem stablePage_eq_three : stablePage = 3 := rfl


theorem serreResidueRank_eq_eight : serreResidueRank = 8 := rfl


theorem aeonColimitObjectCount_eq_three : aeonColimitObjectCount = 3 := rfl


theorem aeonTransitionCount_eq_two : aeonTransitionCount = 2 := rfl


theorem aeonColimitRank_eq_twentyFour : aeonColimitRank = 24 := rfl


theorem d2Bidegree_zero_one : d2Bidegree 0 1 = (2, 0) := rfl


theorem d2Map_comp_toNat_zero (p : ℕ) : (d2Map (d2Map (p : ℤ))).toNat = 0 := rfl

namespace CKMAeonColimit

inductive Concept where
  | Aeon_Three_Colimit | CKM_Matrix | SU3_Color | SU2_Weak | U1_Hypercharge | Three_Generation_SM | Anomaly_Cancelled
  deriving DecidableEq, Repr

/-! The dependency structure is a proposition-valued relation, not a Boolean
table whose selected cells reduce to `true`. A strictly increasing rank proves
the transitive closure is acyclic. The relation formalizes only the declared
finite graph; it does not prove physical causation. -/

def Edge (a b : Concept) : Prop :=
  (a = Concept.Aeon_Three_Colimit ∧ b = Concept.CKM_Matrix) ∨
  (a = Concept.CKM_Matrix ∧ b = Concept.Three_Generation_SM) ∨
  (a = Concept.Three_Generation_SM ∧ b = Concept.SU3_Color) ∨
  (a = Concept.Three_Generation_SM ∧ b = Concept.SU2_Weak) ∨
  (a = Concept.Three_Generation_SM ∧ b = Concept.U1_Hypercharge) ∨
  (a = Concept.Three_Generation_SM ∧ b = Concept.Anomaly_Cancelled)

def conceptRank : Concept → ℕ
  | Concept.Aeon_Three_Colimit => 0
  | Concept.CKM_Matrix => 1
  | Concept.Three_Generation_SM => 2
  | Concept.SU3_Color => 3
  | Concept.SU2_Weak => 3
  | Concept.U1_Hypercharge => 3
  | Concept.Anomaly_Cancelled => 3

theorem edge_rank_strict {a b : Concept} (h : Edge a b) : conceptRank a < conceptRank b := by
  rcases h with h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩; decide
  · rcases h with ⟨rfl, rfl⟩; decide
  · rcases h with ⟨rfl, rfl⟩; decide
  · rcases h with ⟨rfl, rfl⟩; decide
  · rcases h with ⟨rfl, rfl⟩; decide
  · rcases h with ⟨rfl, rfl⟩; decide

theorem transGen_rank_strict {a b : Concept} (h : Relation.TransGen Edge a b) :
    conceptRank a < conceptRank b := by
  induction h with
  | single hab => exact edge_rank_strict hab
  | tail _ hbc ih => exact Nat.lt_trans ih (edge_rank_strict hbc)

theorem edge_acyclic (a : Concept) : ¬ Relation.TransGen Edge a a := by
  intro h
  exact (Nat.lt_irrefl (conceptRank a)) (transGen_rank_strict h)

theorem edge_aeon_generates_ckm :
    Edge Concept.Aeon_Three_Colimit Concept.CKM_Matrix := by
  exact Or.inl ⟨rfl, rfl⟩

theorem edge_ckm_mixes_three_generation_sm :
    Edge Concept.CKM_Matrix Concept.Three_Generation_SM := by
  exact Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem edge_three_generation_sm_carries_su3_color :
    Edge Concept.Three_Generation_SM Concept.SU3_Color := by
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem edge_three_generation_sm_carries_su2_weak :
    Edge Concept.Three_Generation_SM Concept.SU2_Weak := by
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem edge_three_generation_sm_carries_u1_hypercharge :
    Edge Concept.Three_Generation_SM Concept.U1_Hypercharge := by
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

theorem edge_three_generation_sm_cancels_anomaly :
    Edge Concept.Three_Generation_SM Concept.Anomaly_Cancelled := by
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

theorem gauge_and_anomaly_nodes_incomparable :
    ¬ Relation.TransGen Edge Concept.SU3_Color Concept.Anomaly_Cancelled ∧
      ¬ Relation.TransGen Edge Concept.Anomaly_Cancelled Concept.SU3_Color := by
  constructor <;> intro h <;> have hrank := transGen_rank_strict h <;> norm_num [conceptRank] at hrank

end CKMAeonColimit

end noncomputable section
