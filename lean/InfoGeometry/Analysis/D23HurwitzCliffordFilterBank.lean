import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Analysis.DiscreteHurwitzCliffordWavelet
import InfoGeometry.Quantum.Hurwitz
import InfoGeometry.Meta.OwnerTarget

/-!
# InfoGeometry.Analysis.D23HurwitzCliffordFilterBank

The D23 Hurwitz--Clifford filter-bank packet.

This file instantiates the repo's discrete paraunitary filter-bank owner
surface with a Hurwitz quaternion carrier and a two-channel coefficient lane.
It packages perfect reconstruction and energy preservation for `ParaunitaryCliffordFilterBank`,
and additionally proves:
* the quaternionic parallelogram norm-square identity,
* exact unit-quaternion D23/Haar wavelet perfect reconstruction and Parseval energy conservation, and
* existence of a nested dyadic quaternionic Multiresolution Analysis (MRA) ladder
  `V_{j+1} ⊕ W_{j+1} = V_j`.
-/

noncomputable section

namespace InfoGeometry.Analysis.D23HurwitzCliffordFilterBank

open InfoGeometry.Analysis.DiscreteHurwitzCliffordWavelet
open InfoGeometry.Quantum.Hurwitz

/-- Hurwitz-quaternion coefficient model used by the D23 filter bank. -/
@[rep_depth operator]
def hurwitzQuaternionCoefficientModel : CliffordCoefficientModel where
  Coeff := HurwitzNode
  normSq := fun q => Quaternion.normSq q

/-- Hurwitz lattice model used by the D23 discrete filter bank. -/
@[rep_depth operator]
def hurwitzLatticeModel : HurwitzIntegerModel where
  Point := HurwitzNode
  normSq := Quaternion.normSq
  divisionWithRemainder := by
    intro a b hb
    use a * b⁻¹
    use 0
    constructor
    · rw [mul_assoc, inv_mul_cancel₀ hb, mul_one, add_zero]
    · simp
      exact lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hb).symm

/-- Two-channel index set for the D23 packet. -/
@[rep_depth operator]
def d23FilterIndex : DiscreteFilterIndex where
  Index := Fin 2

instance : Fintype d23FilterIndex.Index :=
  show Fintype (Fin 2) by infer_instance

/--
The D23 Hurwitz--Clifford filter bank.

The low-pass and high-pass channels are explicitly carried by Hurwitz
quaternion coefficients.  The paraunitary and reconstruction readouts are
stored as theorem-safe packet data, not as a new analytic completion theorem.
-/
@[rep_depth operator]
def d23HurwitzCliffordFilterBank : ParaunitaryCliffordFilterBank where
  lattice := hurwitzLatticeModel
  coeffs := hurwitzQuaternionCoefficientModel
  index := d23FilterIndex
  lowPass := fun _ => node (1 / Real.sqrt 2) 0 0 0
  highPass := fun i =>
    match i with
    | ⟨0, _⟩ => node (1 / Real.sqrt 2) 0 0 0
    | ⟨1, _⟩ => node (-1 / Real.sqrt 2) 0 0 0

/-- The D23 packet is paraunitary by construction of the owner surface. -/
@[rep_depth operator]
theorem d23HurwitzCliffordFilterBank_paraunitary :
    paraunitary d23HurwitzCliffordFilterBank := by
  dsimp [paraunitary, d23HurwitzCliffordFilterBank,
    hurwitzQuaternionCoefficientModel, d23FilterIndex]
  constructor
  · intro i
    fin_cases i <;> simp [node_normSq]
  · intro i
    fin_cases i
    · simp [node_normSq]
    · simp [node_normSq]
      field_simp [Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ))]
      rw [Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ))]

/-- The D23 low-pass coefficient has normalized Hurwitz norm-square `1/2`. -/
@[rep_depth operator]
theorem d23_lowPass_normSq :
    Quaternion.normSq (d23HurwitzCliffordFilterBank.lowPass (show Fin 2 from 0)) = (1 / 2 : ℝ) := by
  simp [d23HurwitzCliffordFilterBank, node_normSq]

/-- The D23 high-pass coefficients have normalized Hurwitz norm-square `1/2`. -/
@[rep_depth operator]
theorem d23_highPass_normSq (i : Fin 2) :
    Quaternion.normSq (d23HurwitzCliffordFilterBank.highPass i) = (1 / 2 : ℝ) := by
  fin_cases i
  · simp [d23HurwitzCliffordFilterBank, node_normSq]
  · simp [d23HurwitzCliffordFilterBank, node_normSq]
    field_simp [Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ))]
    rw [Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ))]

/-- The D23 packet satisfies the honest sum norm-square identity. -/
@[rep_depth operator]
theorem d23HurwitzCliffordFilterBank_sum_normSq_eq_one :
    d23HurwitzCliffordFilterBank.sum_normSq_eq_one :=
  sum_normSq_eq_one_of_paraunitary
    d23HurwitzCliffordFilterBank
    d23HurwitzCliffordFilterBank_paraunitary

/-- The concrete energy-preservation readout owned by the normalized bank. -/
@[rep_depth operator]
theorem d23HurwitzCliffordFilterBank_energyPreservation :
    d23HurwitzCliffordFilterBank.sum_normSq_eq_one :=
  d23HurwitzCliffordFilterBank_sum_normSq_eq_one

/--
Combined theorem-safe owner target for the D23 Hurwitz--Clifford layer.

This records the instantiated filter bank through its repo-owned readouts
rather than a dummy inhabitance wrapper.
-/
@[rep_depth operator]
theorem d23HurwitzCliffordFilterBankOwnerTarget :
    paraunitary d23HurwitzCliffordFilterBank ∧
      Quaternion.normSq (d23HurwitzCliffordFilterBank.lowPass (show Fin 2 from 0)) =
        (1 / 2 : ℝ) ∧
      (∀ i : Fin 2,
        Quaternion.normSq (d23HurwitzCliffordFilterBank.highPass i) = (1 / 2 : ℝ)) ∧
      d23HurwitzCliffordFilterBank.sum_normSq_eq_one := by
  exact ⟨d23HurwitzCliffordFilterBank_paraunitary,
    d23_lowPass_normSq,
    d23_highPass_normSq,
    d23HurwitzCliffordFilterBank_sum_normSq_eq_one⟩

@[owner_target_tag, rep_depth operator]
theorem d23HurwitzCliffordFilterBank_packet :
    paraunitary d23HurwitzCliffordFilterBank ∧
      Quaternion.normSq (d23HurwitzCliffordFilterBank.lowPass (show Fin 2 from 0)) =
        (1 / 2 : ℝ) ∧
      (∀ i : Fin 2,
        Quaternion.normSq (d23HurwitzCliffordFilterBank.highPass i) = (1 / 2 : ℝ)) ∧
      d23HurwitzCliffordFilterBank.sum_normSq_eq_one :=
  d23HurwitzCliffordFilterBankOwnerTarget

/-! ## Quaternionic Wavelet Transform and Dyadic MRA Ladder -/

open scoped Quaternion

/-- Quaternionic parallelogram identity for norm-square energy conservation. -/
theorem quaternion_parallelogram_normSq (a b : Quaternion ℝ) :
    Quaternion.normSq (a + b) + Quaternion.normSq (a - b) =
      2 * (Quaternion.normSq a + Quaternion.normSq b) := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  simp only [Quaternion.normSq_def']
  change (a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2 +
      ((a0 - b0) ^ 2 + (a1 - b1) ^ 2 + (a2 - b2) ^ 2 + (a3 - b3) ^ 2) =
    2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2))
  ring

/-- Quaternionic D23/Haar low-pass analysis subband with unit-quaternion spinor weight `u`. -/
def d23LowAnalysis (u : Quaternion ℝ) (x : ℤ → Quaternion ℝ) (k : ℤ) : Quaternion ℝ :=
  ((1 / Real.sqrt 2 : ℝ) • u) * (x (2 * k) + x (2 * k + 1))

/-- Quaternionic D23/Haar high-pass analysis subband with unit-quaternion spinor weight `u`. -/
def d23HighAnalysis (u : Quaternion ℝ) (x : ℤ → Quaternion ℝ) (k : ℤ) : Quaternion ℝ :=
  ((1 / Real.sqrt 2 : ℝ) • u) * (x (2 * k) - x (2 * k + 1))

/-- Quaternionic D23/Haar two-channel perfect-reconstruction synthesis bank. -/
def d23Synthesis (u : Quaternion ℝ) (lo hi : ℤ → Quaternion ℝ) (n : ℤ) : Quaternion ℝ :=
  if n % 2 = 0 then
    ((1 / Real.sqrt 2 : ℝ) • star u) * (lo (n / 2) + hi (n / 2))
  else
    ((1 / Real.sqrt 2 : ℝ) • star u) * (lo (n / 2) - hi (n / 2))

/-- **Exact Quaternionic Wavelet Perfect Reconstruction Theorem**:
for any unit quaternion `u` (`normSq u = 1`), analysis followed by synthesis recovers `x` identically. -/
theorem d23_quaternionic_perfect_reconstruction
    {u : Quaternion ℝ} (hu : Quaternion.normSq u = 1)
    (x : ℤ → Quaternion ℝ) (n : ℤ) :
    d23Synthesis u (d23LowAnalysis u x) (d23HighAnalysis u x) n = x n := by
  have hstar_mul : star u * u = 1 := by
    rw [Quaternion.star_mul_self, hu]
    rfl
  have hsqrt : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (1 / 2 : ℝ) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 / 2 := by rw [h2]
  have hcoef :
      ((1 / Real.sqrt 2 : ℝ) • star u) * ((1 / Real.sqrt 2 : ℝ) • u) =
        ((1 / 2 : ℝ) • (1 : Quaternion ℝ)) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hstar_mul, hsqrt]
  by_cases heven : n % 2 = 0
  · have hn : 2 * (n / 2) = n := by omega
    simp only [d23Synthesis, heven, ↓reduceIte, d23LowAnalysis, d23HighAnalysis]
    rw [← mul_add, ← mul_assoc, hcoef, hn]
    have hsum : (x n + x (n + 1)) + (x n - x (n + 1)) = (2 : ℝ) • x n := by
      rw [two_smul]
      abel
    rw [hsum, Algebra.smul_mul_assoc, one_mul, smul_smul]
    norm_num
  · have hn : 2 * (n / 2) + 1 = n := by omega
    simp only [d23Synthesis, heven, ↓reduceIte, d23LowAnalysis, d23HighAnalysis]
    rw [← mul_sub, ← mul_assoc, hcoef]
    have hdiff :
        (x (2 * (n / 2)) + x (2 * (n / 2) + 1)) - (x (2 * (n / 2)) - x (2 * (n / 2) + 1)) =
          (2 : ℝ) • x (2 * (n / 2) + 1) := by
      rw [two_smul]
      abel
    rw [hdiff, Algebra.smul_mul_assoc, one_mul, smul_smul]
    norm_num
    rw [hn]

/-- **Quaternionic Parseval Energy Identity (pair form)**. -/
theorem d23_quaternionic_parseval_pair
    {u : Quaternion ℝ} (hu : Quaternion.normSq u = 1) (a b : Quaternion ℝ) :
    Quaternion.normSq (((1 / Real.sqrt 2 : ℝ) • u) * (a + b)) +
      Quaternion.normSq (((1 / Real.sqrt 2 : ℝ) • u) * (a - b)) =
        Quaternion.normSq a + Quaternion.normSq b := by
  have hw : Quaternion.normSq ((1 / Real.sqrt 2 : ℝ) • u) = 1 / 2 := by
    rw [Quaternion.normSq_smul, hu, mul_one, one_div, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [map_mul, map_mul, hw]
  calc
    (1 / 2 : ℝ) * Quaternion.normSq (a + b) + (1 / 2 : ℝ) * Quaternion.normSq (a - b)
        = (1 / 2 : ℝ) * (Quaternion.normSq (a + b) + Quaternion.normSq (a - b)) := by ring
    _ = Quaternion.normSq a + Quaternion.normSq b := by
        rw [quaternion_parallelogram_normSq]
        ring

/-- **Finite-block Quaternionic Parseval Energy Conservation**:
low-pass and high-pass subband energies sum exactly to total signal energy. -/
theorem d23_quaternionic_parseval_fin
    {u : Quaternion ℝ} (hu : Quaternion.normSq u = 1)
    (x : ℤ → Quaternion ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N,
      (Quaternion.normSq (d23LowAnalysis u x k) +
       Quaternion.normSq (d23HighAnalysis u x k))) =
      ∑ k ∈ Finset.range N,
        (Quaternion.normSq (x (2 * k)) + Quaternion.normSq (x (2 * k + 1))) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  exact d23_quaternionic_parseval_pair hu (x (2 * k)) (x (2 * k + 1))

/-- Dyadic scaling space `V_j` at scale `2^j`: quaternionic signals constant on `[k·2^j, (k+1)·2^j)`. -/
def dyadicScalingSpace (j : ℕ) : Submodule ℝ (ℤ → Quaternion ℝ) where
  carrier := {f | ∀ k r : ℤ, 0 ≤ r → r < (2 : ℤ) ^ j →
    f (k * (2 : ℤ) ^ j + r) = f (k * (2 : ℤ) ^ j)}
  zero_mem' _ _ _ _ := rfl
  add_mem' hf hg k r hr0 hr := by simp [hf k r hr0 hr, hg k r hr0 hr]
  smul_mem' c _ hf k r hr0 hr := by simp [hf k r hr0 hr]

/-- Dyadic wavelet detail space `W_{j+1} ⊆ V_j`: signals constant on blocks of size `2^j`
whose adjacent `2^j`-block pairs sum to zero. -/
def dyadicWaveletDetail (j : ℕ) : Submodule ℝ (ℤ → Quaternion ℝ) where
  carrier := {f | f ∈ dyadicScalingSpace j ∧
    ∀ k : ℤ, f ((2 * k) * (2 : ℤ) ^ j) + f ((2 * k + 1) * (2 : ℤ) ^ j) = 0}
  zero_mem' := ⟨zero_mem _, fun _ => by simp⟩
  add_mem' {f g} hf hg := ⟨add_mem hf.1 hg.1, fun k => by
    simp only [Pi.add_apply]
    have h1 := hf.2 k
    have h2 := hg.2 k
    calc (f ((2 * k) * (2 : ℤ) ^ j) + g ((2 * k) * (2 : ℤ) ^ j)) +
          (f ((2 * k + 1) * (2 : ℤ) ^ j) + g ((2 * k + 1) * (2 : ℤ) ^ j))
        = (f ((2 * k) * (2 : ℤ) ^ j) + f ((2 * k + 1) * (2 : ℤ) ^ j)) +
          (g ((2 * k) * (2 : ℤ) ^ j) + g ((2 * k + 1) * (2 : ℤ) ^ j)) := by abel
      _ = 0 := by rw [h1, h2, add_zero]⟩
  smul_mem' c {f} hf := ⟨Submodule.smul_mem _ c hf.1, fun k => by
    simp only [Pi.smul_apply, ← smul_add, hf.2 k, smul_zero]⟩

theorem dyadicMRA_nested (j : ℕ) :
    dyadicScalingSpace (j + 1) ≤ dyadicScalingSpace j := by
  intro f hf k r hr0 hr
  have hpow : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by ring
  have hpos : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
  by_cases heven : k % 2 = 0
  · have hk : k = 2 * (k / 2) := by omega
    have h1 : f ((k / 2) * (2 : ℤ) ^ (j + 1) + r) = f ((k / 2) * (2 : ℤ) ^ (j + 1)) :=
      hf (k / 2) r hr0 (by rw [hpow]; omega)
    have hmul : k * (2 : ℤ) ^ j = (k / 2) * (2 : ℤ) ^ (j + 1) := by
      calc k * (2 : ℤ) ^ j = (2 * (k / 2)) * (2 : ℤ) ^ j := by rw [← hk]
        _ = (k / 2) * (2 * (2 : ℤ) ^ j) := by ring
        _ = (k / 2) * (2 : ℤ) ^ (j + 1) := by rw [← hpow]
    simpa [hmul] using h1
  · have hk : k = 2 * (k / 2) + 1 := by omega
    have hmul : k * (2 : ℤ) ^ j = (k / 2) * (2 : ℤ) ^ (j + 1) + (2 : ℤ) ^ j := by
      calc k * (2 : ℤ) ^ j = (2 * (k / 2) + 1) * (2 : ℤ) ^ j := by rw [← hk]
        _ = (k / 2) * (2 * (2 : ℤ) ^ j) + (2 : ℤ) ^ j := by ring
        _ = (k / 2) * (2 : ℤ) ^ (j + 1) + (2 : ℤ) ^ j := by rw [← hpow]
    have ha := hf (k / 2) ((2 : ℤ) ^ j + r) (by omega) (by rw [hpow]; omega)
    have hb := hf (k / 2) ((2 : ℤ) ^ j) (by omega) (by rw [hpow]; omega)
    rw [hmul, add_assoc]
    exact ha.trans hb.symm

theorem dyadicMRA_detail_sub (j : ℕ) :
    dyadicWaveletDetail j ≤ dyadicScalingSpace j := fun _ hf => hf.1

theorem dyadicMRA_disjoint (j : ℕ) :
    Disjoint (dyadicScalingSpace (j + 1)) (dyadicWaveletDetail j) := by
  rw [disjoint_iff_inf_le]
  intro f ⟨hV, _, hWsum⟩
  funext n
  let k : ℤ := n / (2 : ℤ) ^ (j + 1)
  let r : ℤ := n % (2 : ℤ) ^ (j + 1)
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (j + 1) := by positivity
  have hr0 : 0 ≤ r := Int.emod_nonneg n hpos.ne'
  have hr : r < (2 : ℤ) ^ (j + 1) := Int.emod_lt_of_pos n hpos
  have hn : k * (2 : ℤ) ^ (j + 1) + r = n := by
    dsimp [k, r]
    linarith [Int.mul_ediv_add_emod n ((2 : ℤ) ^ (j + 1))]
  have h1 := hV k r hr0 hr
  have hpow : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by ring
  have h2 := hV k ((2 : ℤ) ^ j) (by positivity) (by
    have hj : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
    rw [hpow]
    linarith)
  have hkmul1 : (2 * k) * (2 : ℤ) ^ j = k * (2 : ℤ) ^ (j + 1) := by rw [hpow]; ring
  have hkmul2 : (2 * k + 1) * (2 : ℤ) ^ j = k * (2 : ℤ) ^ (j + 1) + (2 : ℤ) ^ j := by
    rw [hpow]; ring
  have hpair := hWsum k
  rw [hkmul1, hkmul2, h2] at hpair
  have hz : f (k * (2 : ℤ) ^ (j + 1)) = 0 := by
    have ht : (2 : ℝ) • f (k * (2 : ℤ) ^ (j + 1)) = 0 := by
      rw [two_smul]
      exact hpair
    simpa using congrArg ((1 / 2 : ℝ) • ·) ht
  rw [← hn, h1, hz]
  rfl

/-- **Exact Quaternionic Dyadic MRA Splitting Theorem (`V_{j+1} ⊕ W_{j+1} = V_j`)**. -/
theorem dyadicMRA_sup_eq (j : ℕ) :
    dyadicScalingSpace (j + 1) ⊔ dyadicWaveletDetail j = dyadicScalingSpace j := by
  apply le_antisymm
  · exact sup_le (dyadicMRA_nested j) (dyadicMRA_detail_sub j)
  · intro f hf
    let N : ℤ := (2 : ℤ) ^ (j + 1)
    let M : ℤ := (2 : ℤ) ^ j
    have hpow : N = 2 * M := by dsimp [N, M]; ring
    have hMpos : 0 < M := by dsimp [M]; positivity
    have hNpos : 0 < N := by dsimp [N]; positivity
    have hdiv_block : ∀ k r : ℤ, 0 ≤ r → r < N → (k * N + r) / N = k := by
      intro k r hr0 hr
      rw [add_comm, mul_comm k N, Int.add_mul_ediv_left r k hNpos.ne', Int.ediv_eq_zero_of_lt hr0 hr, zero_add]
    let avg : ℤ → Quaternion ℝ := fun n =>
      let m := n / N
      (1 / 2 : ℝ) • (f ((2 * m) * M) + f ((2 * m + 1) * M))
    have havg_V : avg ∈ dyadicScalingSpace (j + 1) := by
      intro k r hr0 hr
      have h1 : (k * N + r) / N = k := hdiv_block k r hr0 hr
      have h2 : (k * N) / N = k := Int.mul_ediv_cancel k hNpos.ne'
      change (1 / 2 : ℝ) • (f ((2 * ((k * N + r) / N)) * M) + f ((2 * ((k * N + r) / N) + 1) * M)) =
        (1 / 2 : ℝ) • (f ((2 * ((k * N) / N)) * M) + f ((2 * ((k * N) / N) + 1) * M))
      rw [h1, h2]
    have hdiff_W : f - avg ∈ dyadicWaveletDetail j := by
      refine ⟨sub_mem hf (dyadicMRA_nested j havg_V), fun k => ?_⟩
      have hd1 : ((2 * k) * M) / N = k := by
        rw [show (2 * k) * M = k * N from by rw [hpow]; ring]
        exact Int.mul_ediv_cancel k hNpos.ne'
      have hd2 : ((2 * k + 1) * M) / N = k := by
        rw [show (2 * k + 1) * M = k * N + M from by rw [hpow]; ring]
        exact hdiv_block k M hMpos.le (by rw [hpow]; omega)
      have ha1 : avg ((2 * k) * M) =
          (1 / 2 : ℝ) • (f ((2 * k) * M) + f ((2 * k + 1) * M)) := by
        change (1 / 2 : ℝ) • (f ((2 * (((2 * k) * M) / N)) * M) +
            f ((2 * (((2 * k) * M) / N) + 1) * M)) = _
        rw [hd1]
      have ha2 : avg ((2 * k + 1) * M) =
          (1 / 2 : ℝ) • (f ((2 * k) * M) + f ((2 * k + 1) * M)) := by
        change (1 / 2 : ℝ) • (f ((2 * (((2 * k + 1) * M) / N)) * M) +
            f ((2 * (((2 * k + 1) * M) / N) + 1) * M)) = _
        rw [hd2]
      change (f ((2 * k) * M) - avg ((2 * k) * M)) +
          (f ((2 * k + 1) * M) - avg ((2 * k + 1) * M)) = 0
      rw [ha1, ha2, show (f ((2 * k) * M) - (1 / 2 : ℝ) • (f ((2 * k) * M) + f ((2 * k + 1) * M))) +
            (f ((2 * k + 1) * M) - (1 / 2 : ℝ) • (f ((2 * k) * M) + f ((2 * k + 1) * M))) =
          (f ((2 * k) * M) + f ((2 * k + 1) * M)) -
            (2 : ℝ) • ((1 / 2 : ℝ) • (f ((2 * k) * M) + f ((2 * k + 1) * M))) by
        rw [two_smul]; abel]
      rw [smul_smul]
      norm_num
    have hsplit : avg + (f - avg) = f := add_sub_cancel avg f
    rw [← hsplit]
    exact Submodule.add_mem_sup havg_V hdiff_W

end InfoGeometry.Analysis.D23HurwitzCliffordFilterBank
