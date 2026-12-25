/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Arithmetic audit of the ⁶⁴Ge AGATA proposal

Source: F. F. Zeng et al., “Coherent contributions of protons and neutrons to
octupole collectivity: lifetime measurement of the 3⁻ octupole state in ⁶⁴Ge,”
proposal dated 20 June 2026 (supplied file `Ge64-LOI-AGATA-ZD (4).pdf`). Page
numbers below refer to that seven-page proposal.

This module transcribes the proposal's displayed planning numbers as exact
rationals solely to check their arithmetic. The source labels the detection
rate, efficiency, feeding intensity, and fast-component gate as estimates;
these declarations are not measurements and do not add uncertainty analysis.

The proposal gives two different energies for the same 3⁻ → 2⁺₁ branch on
pages 5 and 6. This file records that discrepancy without choosing which value
is correct.

The proposal's reference [19], Farnea et al., *Physics Letters B* 551 (2003),
56–62, DOI 10.1016/S0370-2693(02)03022-8, reports the comparison 5⁻ → 4⁺ line
at 1665 keV and gives a 5⁻ lifetime of 24.2 ps, with asymmetric errors of
plus 3.5 ps and minus 2.9 ps. The source check below records these separately
from the proposal's printed 1.665 keV and 16.8 ps values; it does not assume
the proposal intended to quote that later lifetime measurement.
-/

namespace InfoGeometry.Physics.NuclearGe64ProposalAudit

/-- The proposal targets ⁶⁴Ge, whose mass number is 64. -/
def targetMassNumber : ℕ := 64

/-- Germanium has proton number 32; the target isotope has 32 neutrons. -/
def targetProtonNumber : ℕ := 32
def targetNeutronNumber : ℕ := 32

/-- The target isotope's proton and neutron numbers sum to its mass number. -/
theorem target_nucleon_numbers_sum_to_mass :
    targetProtonNumber + targetNeutronNumber = targetMassNumber := by
  norm_num [targetProtonNumber, targetNeutronNumber, targetMassNumber]

/-- Page 4's literal target-region label says `N = Z = 34`. -/
def pageFourEqualProtonNeutronNumber : ℕ := 34

/-- Reading the page 4 label as the exact proton and neutron numbers would
    require mass number 68, not the proposal's ⁶⁴Ge target. The broader
    approximate region label is not ruled out by this literal consistency check. -/
theorem pageFourExactIsotopeLabel_conflicts_with_mass_number :
    pageFourEqualProtonNeutronNumber + pageFourEqualProtonNeutronNumber ≠
      targetMassNumber := by
  norm_num [pageFourEqualProtonNeutronNumber, targetMassNumber]

/-- Page 4's calculated ⁶⁴Ge E3 strength, in e² fm⁶. -/
def calculatedE3Strength : ℚ := 551

/-- Page 5's approximate rescaling factor inferred from ¹¹⁴Xe. -/
def approximateXeRescalingFactor : ℚ := 4

/-- Exact product of the displayed calculation and the rounded factor. -/
def exactRescaledE3Strength : ℚ :=
  calculatedE3Strength * approximateXeRescalingFactor

/-- Page 5's displayed rescaled strength, in e² fm⁶. -/
def statedRescaledE3Strength : ℚ := 2187

/-- The exact product using factor four is 17 e² fm⁶ above the stated 2187.
    This is consistent with the proposal calling the rescaling factor
    approximate; it is not treated as a substantive physical disagreement. -/
theorem roundedE3RescalingDifference_eq :
    exactRescaledE3Strength - statedRescaledE3Strength = 17 := by
  norm_num [exactRescaledE3Strength, calculatedE3Strength,
    approximateXeRescalingFactor, statedRescaledE3Strength]

/-- Page 6: estimated detected 3⁻ population rate, in events per second. -/
def detectedStateRatePerSecond : ℚ := 17 / 10

/-- Page 6: estimated total ⁶⁴Ge production rate, in events per second. -/
def productionRatePerSecond : ℚ := 180

/-- Page 6: stated fraction of produced ⁶⁴Ge nuclei populating the 3⁻ state. -/
def threeMinusPopulationFraction : ℚ := 5 / 100

/-- Page 6: stated efficiency for detecting the single α particle. -/
def singleAlphaDetectionEfficiency : ℚ := 20 / 100

/-- Detected 3⁻ population rate implied by the three displayed central values.
    Treating the rounded estimates as exact gives 1.8 pps. -/
def displayedDetectedStateRatePerSecond : ℚ :=
  productionRatePerSecond * threeMinusPopulationFraction *
    singleAlphaDetectionEfficiency

/-- Difference between the rate implied by the displayed factors and the
    separately stated 1.7 pps estimate. This records a rounding/input gap; it
    does not claim that approximate proposal estimates must multiply exactly. -/
def displayedDetectedStateRateDifferencePerSecond : ℚ :=
  displayedDetectedStateRatePerSecond - detectedStateRatePerSecond

theorem displayedDetectedStateRatePerSecond_eq :
    displayedDetectedStateRatePerSecond = 9 / 5 := by
  norm_num [displayedDetectedStateRatePerSecond, productionRatePerSecond,
    threeMinusPopulationFraction, singleAlphaDetectionEfficiency]

theorem displayedDetectedStateRateDifferencePerSecond_eq :
    displayedDetectedStateRateDifferencePerSecond = 1 / 10 := by
  norm_num [displayedDetectedStateRateDifferencePerSecond,
    displayedDetectedStateRatePerSecond, detectedStateRatePerSecond,
    productionRatePerSecond, threeMinusPopulationFraction,
    singleAlphaDetectionEfficiency]

/-- Page 6: approximate AGATA efficiency at 2 MeV. -/
def gammaEfficiency : ℚ := 3 / 100

/-- Seconds in one day. -/
def secondsPerDay : ℚ := 86400

/-- Page 6: stated intensity of the transition feeding the 3⁻ state. -/
def feedingTransitionIntensity : ℚ := 22 / 1000

/-- Page 6: assumed share selected by the fast-component gate. -/
def fastComponentShare : ℚ := 3 / 5

/-- Central production cross section quoted on page 5, in microbarns. -/
def quotedProductionCrossSectionMicrobarn : ℚ := 640

/-- Quoted uncertainty on the production cross section, in microbarns. -/
def quotedProductionCrossSectionErrorMicrobarn : ℚ := 70

/-- Lower endpoint of the proposal's quoted cross-section interval. -/
def lowerProductionCrossSectionMicrobarn : ℚ :=
  quotedProductionCrossSectionMicrobarn - quotedProductionCrossSectionErrorMicrobarn

/-- Upper endpoint of the proposal's quoted cross-section interval. -/
def upperProductionCrossSectionMicrobarn : ℚ :=
  quotedProductionCrossSectionMicrobarn + quotedProductionCrossSectionErrorMicrobarn

/-- A conditional sensitivity model: hold the other production inputs fixed
and scale the proposal's 180 pps estimate linearly with cross section,
normalized at the quoted 640 μb central value. The proposal quotes the cross
section at 125 MeV but also gives 119 MeV at the target center, so this is not
an experimental uncertainty propagation without an additional energy model. -/
def crossSectionScaledProductionRate (crossSectionMicrobarn : ℚ) : ℚ :=
  (productionRatePerSecond / quotedProductionCrossSectionMicrobarn) *
    crossSectionMicrobarn

def crossSectionScaledDetectedRate (crossSectionMicrobarn : ℚ) : ℚ :=
  crossSectionScaledProductionRate crossSectionMicrobarn *
    (threeMinusPopulationFraction * singleAlphaDetectionEfficiency)

/-- Gated-count sensitivity under the same fixed-input scaling model. -/
def crossSectionScaledGatedCountsPerDay (crossSectionMicrobarn : ℚ) : ℚ :=
  crossSectionScaledDetectedRate crossSectionMicrobarn *
    (gammaEfficiency * secondsPerDay * feedingTransitionIntensity * fastComponentShare)

/-- Monotonicity of the detected rate in the conditional linear cross-section
model, for cross sections in the quoted 640 ± 70 μb interval. -/
theorem crossSectionScaledDetectedRate_bounds (crossSectionMicrobarn : ℚ)
    (hLower : lowerProductionCrossSectionMicrobarn ≤ crossSectionMicrobarn)
    (hUpper : crossSectionMicrobarn ≤ upperProductionCrossSectionMicrobarn) :
    crossSectionScaledDetectedRate lowerProductionCrossSectionMicrobarn ≤
        crossSectionScaledDetectedRate crossSectionMicrobarn ∧
      crossSectionScaledDetectedRate crossSectionMicrobarn ≤
        crossSectionScaledDetectedRate upperProductionCrossSectionMicrobarn := by
  have hScale : 0 ≤ productionRatePerSecond / quotedProductionCrossSectionMicrobarn := by
    norm_num [productionRatePerSecond, quotedProductionCrossSectionMicrobarn]
  have hDetection : 0 ≤ threeMinusPopulationFraction * singleAlphaDetectionEfficiency := by
    norm_num [threeMinusPopulationFraction, singleAlphaDetectionEfficiency]
  have hProductionLower :
      crossSectionScaledProductionRate lowerProductionCrossSectionMicrobarn ≤
        crossSectionScaledProductionRate crossSectionMicrobarn := by
    unfold crossSectionScaledProductionRate
    exact mul_le_mul_of_nonneg_left hLower hScale
  have hProductionUpper :
      crossSectionScaledProductionRate crossSectionMicrobarn ≤
        crossSectionScaledProductionRate upperProductionCrossSectionMicrobarn := by
    unfold crossSectionScaledProductionRate
    exact mul_le_mul_of_nonneg_left hUpper hScale
  constructor
  · unfold crossSectionScaledDetectedRate
    exact mul_le_mul_of_nonneg_right hProductionLower hDetection
  · unfold crossSectionScaledDetectedRate
    exact mul_le_mul_of_nonneg_right hProductionUpper hDetection

/-- Exact detected-rate endpoints in the conditional linear sensitivity model,
in events per second. -/
theorem crossSectionScaledDetectedRate_endpoints :
    crossSectionScaledDetectedRate lowerProductionCrossSectionMicrobarn =
        513 / 320 ∧
      crossSectionScaledDetectedRate upperProductionCrossSectionMicrobarn =
        639 / 320 := by
  constructor <;>
    norm_num [crossSectionScaledDetectedRate, crossSectionScaledProductionRate,
      lowerProductionCrossSectionMicrobarn, upperProductionCrossSectionMicrobarn,
      quotedProductionCrossSectionMicrobarn, quotedProductionCrossSectionErrorMicrobarn,
      productionRatePerSecond, threeMinusPopulationFraction,
      singleAlphaDetectionEfficiency]

/-- The proposal's stated 1.7 pps detected-state rate lies inside the rate
interval obtained by proportionally scaling 180 pps across 640 ± 70 μb. -/
theorem statedDetectedRate_within_crossSectionScaled_interval :
    crossSectionScaledDetectedRate lowerProductionCrossSectionMicrobarn ≤
        detectedStateRatePerSecond ∧
      detectedStateRatePerSecond ≤
        crossSectionScaledDetectedRate upperProductionCrossSectionMicrobarn := by
  rcases crossSectionScaledDetectedRate_endpoints with ⟨hLower, hUpper⟩
  rw [hLower, hUpper]
  norm_num [detectedStateRatePerSecond]

/-- Exact gated-count estimate at the upper cross-section endpoint in the
conditional proportional-scaling model. -/
theorem crossSectionScaledGatedCounts_upper_eq :
    crossSectionScaledGatedCountsPerDay upperProductionCrossSectionMicrobarn =
      1708047 / 25000 := by
  norm_num [crossSectionScaledGatedCountsPerDay, crossSectionScaledDetectedRate,
    crossSectionScaledProductionRate, upperProductionCrossSectionMicrobarn,
    quotedProductionCrossSectionMicrobarn, quotedProductionCrossSectionErrorMicrobarn,
    productionRatePerSecond, threeMinusPopulationFraction,
    singleAlphaDetectionEfficiency, gammaEfficiency, secondsPerDay,
    feedingTransitionIntensity, fastComponentShare]

/-- The proposal's stated approximate gated count target on page 6. -/
def statedGatedCountsPerDay : ℚ := 75

/-- Even at the upper cross-section endpoint, the displayed efficiency,
feeding-intensity, and fast-gate factors give fewer than 75 counts per day in
the conditional proportional-scaling model. -/
theorem crossSectionScaledGatedCounts_upper_lt_75 :
    crossSectionScaledGatedCountsPerDay upperProductionCrossSectionMicrobarn <
      statedGatedCountsPerDay := by
  rw [crossSectionScaledGatedCounts_upper_eq]
  norm_num [statedGatedCountsPerDay]

/-- Page 6: relative photon intensity assigned to the E3 branch. -/
def e3PhotonIntensity : ℚ := 5

/-- Page 6: relative photon intensity assigned to the E1+M2 branch. -/
def e1m2PhotonIntensity : ℚ := 100

/-- Normalized share of the listed photon intensities carried by the E3 line.
    This is a gamma-count fraction, not a conversion-corrected total decay-rate
    fraction. -/
def normalizedE3PhotonFraction : ℚ :=
  e3PhotonIntensity / (e3PhotonIntensity + e1m2PhotonIntensity)

theorem normalizedE3PhotonFraction_eq :
    normalizedE3PhotonFraction = 1 / 21 := by
  norm_num [normalizedE3PhotonFraction, e3PhotonIntensity,
    e1m2PhotonIntensity]

/-- The proposal's ungated one-day count estimate from its displayed factors. -/
def ungatedCountsPerDay : ℚ :=
  detectedStateRatePerSecond * gammaEfficiency * secondsPerDay

/-- The gated one-day count estimate from the displayed rate, efficiency,
    feeding intensity, and fast-component share. -/
def gatedCountsPerDay : ℚ :=
  ungatedCountsPerDay * feedingTransitionIntensity * fastComponentShare

/-- Arithmetic difference between the stated target and the product of the
    displayed central estimates. This is a diagnostic, not a correction to the
    approximate experimental estimate. -/
def displayedCountShortfallPerDay : ℚ :=
  statedGatedCountsPerDay - gatedCountsPerDay

/-- Multiplicative factor that would scale the displayed product to the stated
    target, if all displayed inputs were treated as exact. -/
def factorToReachStatedCount : ℚ :=
  statedGatedCountsPerDay / gatedCountsPerDay

theorem ungatedCountsPerDay_eq : ungatedCountsPerDay = 22032 / 5 := by
  norm_num [ungatedCountsPerDay, detectedStateRatePerSecond,
    gammaEfficiency, secondsPerDay]

theorem gatedCountsPerDay_eq : gatedCountsPerDay = 181764 / 3125 := by
  norm_num [gatedCountsPerDay, ungatedCountsPerDay,
    detectedStateRatePerSecond, gammaEfficiency, secondsPerDay,
    feedingTransitionIntensity, fastComponentShare]

/-- Under the listed factors, the gated estimate is below the proposal's
    stated 75 counts per day. Any extra factor needed to obtain 75 is not
    specified by these displayed inputs. -/
theorem displayedFactors_give_fewer_than_75_counts : gatedCountsPerDay < 75 := by
  norm_num [gatedCountsPerDay, ungatedCountsPerDay,
    detectedStateRatePerSecond, gammaEfficiency, secondsPerDay,
    feedingTransitionIntensity, fastComponentShare]

/-- Treating the rounded planning inputs as exact, their product is short of
    the stated target by 16.83552 counts per day. -/
theorem displayedCountShortfallPerDay_eq :
    displayedCountShortfallPerDay = 52611 / 3125 := by
  norm_num [displayedCountShortfallPerDay, statedGatedCountsPerDay,
    gatedCountsPerDay, ungatedCountsPerDay, detectedStateRatePerSecond,
    gammaEfficiency, secondsPerDay, feedingTransitionIntensity,
    fastComponentShare]

/-- Treating the rounded planning inputs as exact, a factor of about 1.28945
    takes their product to the proposal's stated count target. -/
theorem factorToReachStatedCount_eq :
    factorToReachStatedCount = 78125 / 60588 := by
  norm_num [factorToReachStatedCount, statedGatedCountsPerDay,
    gatedCountsPerDay, ungatedCountsPerDay, detectedStateRatePerSecond,
    gammaEfficiency, secondsPerDay, feedingTransitionIntensity,
    fastComponentShare]

/-- Page 5 transcribes the 3⁻ → 2⁺₁ transition energy as 2.086 MeV. -/
def branchEnergyPageFiveMeV : ℚ := 2086 / 1000

/-- Page 6 transcribes the same branch energy as 2.068 MeV. -/
def branchEnergyPageSixMeV : ℚ := 2068 / 1000

/-- Difference between the two transcribed branch energies, in MeV. -/
def branchEnergyDifferenceMeV : ℚ :=
  branchEnergyPageFiveMeV - branchEnergyPageSixMeV

/-- The two displayed decimal values are unequal; the proposal needs a source
    check before one is selected as the energy input to an E3-rate calculation. -/
theorem branchEnergy_transcriptions_differ :
    branchEnergyPageFiveMeV ≠ branchEnergyPageSixMeV := by
  norm_num [branchEnergyPageFiveMeV, branchEnergyPageSixMeV]

/-- The two page values differ by 18 keV. -/
theorem branchEnergyDifferenceMeV_eq :
    branchEnergyDifferenceMeV = 18 / 1000 := by
  norm_num [branchEnergyDifferenceMeV, branchEnergyPageFiveMeV,
    branchEnergyPageSixMeV]

/-- The proposal's level scheme gives the 3⁻ level energy as 2970 keV. -/
def threeMinusLevelEnergyKeV : ℚ := 2970

/-- The proposal's level scheme gives the 2⁺₁ level energy as 902 keV. -/
def firstTwoPlusLevelEnergyKeV : ℚ := 902

/-- Energy difference implied by the two levels in the proposal's scheme. -/
def schemeImpliedBranchEnergyKeV : ℚ :=
  threeMinusLevelEnergyKeV - firstTwoPlusLevelEnergyKeV

/-- The page 6 value, 2068 keV, agrees exactly with the displayed level
scheme; the page 5 value is 18 keV higher. This arithmetic does not replace
checking the evaluated level data. -/
theorem pageSixBranchEnergy_matches_level_difference :
    schemeImpliedBranchEnergyKeV = 1000 * branchEnergyPageSixMeV := by
  norm_num [schemeImpliedBranchEnergyKeV, threeMinusLevelEnergyKeV,
    firstTwoPlusLevelEnergyKeV, branchEnergyPageSixMeV]

/-- The page 5 value exceeds the proposal's level-scheme difference by 18 keV. -/
theorem pageFiveBranchEnergy_exceeds_level_difference_18keV :
    1000 * branchEnergyPageFiveMeV - schemeImpliedBranchEnergyKeV = 18 := by
  norm_num [schemeImpliedBranchEnergyKeV, threeMinusLevelEnergyKeV,
    firstTwoPlusLevelEnergyKeV, branchEnergyPageFiveMeV]

/-- Page 6's experimental narrative specifies a 5 mg/cm² Cu degrader. -/
def narrativeCuDegraderThicknessMgPerCm2 : ℚ := 5

/-- Page 6's final setup summary instead specifies a 1.2 mg/cm² Cu degrader. -/
def summaryCuDegraderThicknessMgPerCm2 : ℚ := 12 / 10

/-- The two degrader thicknesses printed on page 6 differ by 3.8 mg/cm².
This flags a source discrepancy and does not select an intended setting. -/
theorem cuDegraderThickness_discrepancy_eq :
    narrativeCuDegraderThicknessMgPerCm2 - summaryCuDegraderThicknessMgPerCm2 =
      19 / 5 := by
  norm_num [narrativeCuDegraderThicknessMgPerCm2,
    summaryCuDegraderThicknessMgPerCm2]

/-- The proposal prints the comparison 5⁻ → 4⁺ transition as `1.665 keV`. -/
def printedComparisonTransitionEnergyKeV : ℚ := 1665 / 1000

/-- Farnea et al. (the proposal's reference [19]) report this transition at
1665 keV. The proposal's printed number matches the value in MeV, not keV. -/
def farneaComparisonTransitionEnergyKeV : ℚ := 1665

/-- The cited 1665 keV value is exactly 1.665 MeV. -/
theorem farneaComparisonTransitionEnergy_in_MeV :
    farneaComparisonTransitionEnergyKeV / 1000 = printedComparisonTransitionEnergyKeV := by
  norm_num [farneaComparisonTransitionEnergyKeV,
    printedComparisonTransitionEnergyKeV]

/-- Interpreting the printed 1.665 number as keV makes it smaller than the
cited 1665 keV transition by a factor of 1000. -/
theorem comparisonTransition_unit_mismatch_factor :
    farneaComparisonTransitionEnergyKeV =
      1000 * printedComparisonTransitionEnergyKeV := by
  norm_num [farneaComparisonTransitionEnergyKeV,
    printedComparisonTransitionEnergyKeV]

/-- The proposal's figure/text quote a 16.8 ps feeding 5⁻ lifetime. -/
def proposalFeedingFiveMinusLifetimePs : ℚ := 168 / 10

/-- Farnea et al. report a central 5⁻ lifetime of 24.2 ps with a lower
quoted uncertainty of 2.9 ps. -/
def farneaFiveMinusLifetimeCentralPs : ℚ := 242 / 10
def farneaFiveMinusLifetimeLowerErrorPs : ℚ := 29 / 10

/-- The proposal's 16.8 ps value lies below the lower endpoint 21.3 ps of the
quoted Farnea interval. This records a source/value discrepancy; it does not
decide whether the proposal intentionally uses an earlier measurement. -/
theorem proposalFeedingLifetime_below_farnea_quoted_interval :
    proposalFeedingFiveMinusLifetimePs <
      farneaFiveMinusLifetimeCentralPs - farneaFiveMinusLifetimeLowerErrorPs := by
  norm_num [proposalFeedingFiveMinusLifetimePs,
    farneaFiveMinusLifetimeCentralPs, farneaFiveMinusLifetimeLowerErrorPs]

end InfoGeometry.Physics.NuclearGe64ProposalAudit

#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.normalizedE3PhotonFraction_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.target_nucleon_numbers_sum_to_mass
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.pageFourExactIsotopeLabel_conflicts_with_mass_number
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.roundedE3RescalingDifference_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.displayedDetectedStateRatePerSecond_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.displayedDetectedStateRateDifferencePerSecond_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.ungatedCountsPerDay_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.gatedCountsPerDay_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.displayedFactors_give_fewer_than_75_counts
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.displayedCountShortfallPerDay_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.factorToReachStatedCount_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.branchEnergy_transcriptions_differ
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.branchEnergyDifferenceMeV_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.pageSixBranchEnergy_matches_level_difference
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.pageFiveBranchEnergy_exceeds_level_difference_18keV
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.cuDegraderThickness_discrepancy_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.farneaComparisonTransitionEnergy_in_MeV
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.comparisonTransition_unit_mismatch_factor
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.proposalFeedingLifetime_below_farnea_quoted_interval
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.crossSectionScaledDetectedRate_bounds
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.crossSectionScaledDetectedRate_endpoints
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.statedDetectedRate_within_crossSectionScaled_interval
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.crossSectionScaledGatedCounts_upper_eq
#print axioms InfoGeometry.Physics.NuclearGe64ProposalAudit.crossSectionScaledGatedCounts_upper_lt_75
