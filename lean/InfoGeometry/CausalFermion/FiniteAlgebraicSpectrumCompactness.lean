/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteAlgebraicSpectrum
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Bases

set_option autoImplicit false

/-!
# Compactness of finite characteristic-root tuples

This module derives a common coefficient bound along a convergent sequence of
finite complex matrices, uses Mathlib's Cauchy root estimate to obtain a
uniform root bound, and proves multiplicity-preserving subsequence compactness
and convergence of the root-modulus variance along an extracted subsequence.
It proves sequential continuity of the matrix root-modulus variance and
derives full continuity for the standard finite-product matrix topology from
its second-countability.
-/

namespace InfoGeometry.CausalFermion

open Filter Topology

variable {d : ℕ}

/-- A convergent sequence of matrices has a uniform bound on all coefficients
below the fixed-degree characteristic-polynomial leading term. -/
theorem exists_uniform_charpoly_coeff_bound
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    ∃ M : NNReal, ∀ (n : ℕ) (i : Fin d),
      ‖(u n).charpoly.coeff i.val‖₊ ≤ M := by
  classical
  let c : ℕ → Fin d → ℂ := fun n i => (u n).charpoly.coeff i.val
  have hc : Tendsto c atTop (𝓝 fun i : Fin d => A.charpoly.coeff i.val) := by
    rw [tendsto_pi_nhds]
    intro i
    change Tendsto (fun n => (u n).charpoly.coeff i.val) atTop
      (𝓝 (A.charpoly.coeff i.val))
    exact ((continuous_charpoly_coeff (d := d) i.val).tendsto A).comp hu
  have hb := Metric.isBounded_range_of_tendsto c hc
  obtain ⟨R, hRpos, hR⟩ := hb.subset_ball_lt 0 (0 : Fin d → ℂ)
  refine ⟨⟨R, le_of_lt hRpos⟩, ?_⟩
  intro n i
  have hball : c n ∈ Metric.ball (0 : Fin d → ℂ) R := hR ⟨n, rfl⟩
  have hdist : dist (c n) 0 < R := Metric.mem_ball.mp hball
  have hcoord : dist (c n i) ((0 : Fin d → ℂ) i) ≤ R := by
    have hcoord' := (dist_pi_le_iff (le_of_lt hRpos)).mp (le_of_lt hdist)
    exact hcoord' i
  have hreal : (‖(u n).charpoly.coeff i.val‖₊ : ℝ) ≤ R := by
    simpa [c, dist_eq_norm] using hcoord
  exact NNReal.coe_le_coe.mp hreal

/-- Along a convergent matrix sequence, every characteristic root lies in one
common closed ball. Multiplicity is retained because the conclusion ranges
over the full root multiset at each sequence index. -/
theorem exists_uniform_algebraicSpectrum_root_bound
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    ∃ M : NNReal, ∀ n z, z ∈ algebraicSpectrum (u n) →
      ‖z‖₊ < M + 1 := by
  obtain ⟨M, hM⟩ := exists_uniform_charpoly_coeff_bound u A hu
  refine ⟨M, ?_⟩
  intro n z hz
  apply algebraicSpectrum_norm_lt_of_charpoly_coeff_bound (u n) hz M
  intro i hi
  exact hM n ⟨i, hi⟩

/-- Choose multiplicity-preserving root tuples along a convergent matrix
sequence. The common Cauchy bound places all tuples in a compact product of
closed complex balls, so a subsequence converges coordinatewise. -/
theorem exists_convergent_subsequence_of_algebraicSpectrum_enumerations
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    ∃ (r : Fin d → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Classical.choose
        (exists_algebraicSpectrum_enumeration (u (φ n)))) atTop (𝓝 r) := by
  classical
  obtain ⟨M, hM⟩ := exists_uniform_algebraicSpectrum_root_bound u A hu
  let R : ℝ := (M : ℝ) + 1
  let roots (n : ℕ) : Fin d → ℂ := Classical.choose
    (exists_algebraicSpectrum_enumeration (u n))
  have hroots (n : ℕ) :
      (Finset.univ : Finset (Fin d)).val.map (roots n) = algebraicSpectrum (u n) :=
    Classical.choose_spec (exists_algebraicSpectrum_enumeration (u n))
  have hroot_bound (n : ℕ) (i : Fin d) : ‖roots n i‖ ≤ R := by
    have hmem : roots n i ∈ algebraicSpectrum (u n) := by
      rw [← hroots n]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    have hb := hM n (roots n i) hmem
    have hb' : (‖roots n i‖₊ : ℝ) < R := by
      simpa [R] using (NNReal.coe_lt_coe.mpr hb)
    exact le_of_lt (by simpa using hb')
  let rootBall : Fin d → Set ℂ := fun _ => Metric.closedBall 0 R
  have hcompact : IsCompact (Set.pi Set.univ rootBall) :=
    isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) R
  have hmem (n : ℕ) : roots n ∈ Set.pi Set.univ rootBall := by
    intro i hi
    change roots n i ∈ Metric.closedBall (0 : ℂ) R
    exact Metric.mem_closedBall.mpr (by simpa using hroot_bound n i)
  obtain ⟨r, hr, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hmem
  exact ⟨r, φ, hφ, by
    change Tendsto (roots ∘ φ) atTop (𝓝 r)
    exact hlim⟩

/-- Joint continuity of characteristic-polynomial evaluation. -/
theorem continuous_charpoly_eval :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × ℂ =>
      p.1.charpoly.eval p.2) := by
  have heq : (fun p : Matrix (Fin d) (Fin d) ℂ × ℂ => p.1.charpoly.eval p.2) =
      fun p => (Matrix.scalar (Fin d) p.2 - p.1).det := by
    funext p
    exact Matrix.eval_charpoly p.1 p.2
  rw [heq]
  have hscalar : Continuous (fun z : ℂ => Matrix.scalar (Fin d) z) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hij : i = j
    · have heq : (fun z : ℂ => (Matrix.scalar (Fin d) z) i j) = id := by
        funext z
        simp [Matrix.scalar_apply, hij]
      rw [heq]
      exact continuous_id
    · have heq : (fun z : ℂ => (Matrix.scalar (Fin d) z) i j) = fun _ => 0 := by
        funext z
        simp [Matrix.scalar_apply, hij]
      rw [heq]
      exact continuous_const
  have hsm : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × ℂ =>
      Matrix.scalar (Fin d) p.2) := hscalar.comp continuous_snd
  exact (hsm.sub continuous_fst).matrix_det

/-- Every coordinatewise subsequential limit of multiplicity-preserving root
enumerations is a root of the limiting characteristic polynomial. -/
theorem exists_subsequence_limit_tuple_of_algebraicSpectrum
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    ∃ (r : Fin d → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Classical.choose
        (exists_algebraicSpectrum_enumeration (u (φ n)))) atTop (𝓝 r) ∧
      ∀ i : Fin d, A.charpoly.eval (r i) = 0 := by
  classical
  obtain ⟨r, φ, hφ, hlim⟩ :=
    exists_convergent_subsequence_of_algebraicSpectrum_enumerations u A hu
  refine ⟨r, φ, hφ, hlim, ?_⟩
  intro i
  let roots (n : ℕ) : Fin d → ℂ := Classical.choose
    (exists_algebraicSpectrum_enumeration (u n))
  have hroots (n : ℕ) :
      (Finset.univ : Finset (Fin d)).val.map (roots n) = algebraicSpectrum (u n) :=
    Classical.choose_spec (exists_algebraicSpectrum_enumeration (u n))
  have hroot_mem (n : ℕ) : roots (φ n) i ∈ algebraicSpectrum (u (φ n)) := by
    rw [← hroots (φ n)]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have hroot (n : ℕ) : (u (φ n)).charpoly.eval (roots (φ n) i) = 0 := by
    apply Polynomial.isRoot_of_mem_roots
    simpa [algebraicSpectrum] using hroot_mem n
  have huφ : Tendsto (fun n => u (φ n)) atTop (𝓝 A) :=
    hu.comp hφ.tendsto_atTop
  have hcoord : Tendsto (fun n => roots (φ n) i) atTop (𝓝 (r i)) :=
    (tendsto_pi_nhds.mp hlim) i
  have hpair : Tendsto (fun n => (u (φ n), roots (φ n) i)) atTop
      (𝓝 (A, r i)) := Filter.Tendsto.prodMk_nhds huφ hcoord
  have heval := (continuous_charpoly_eval (d := d)).tendsto (A, r i)
  have hEvalLim : Tendsto
      (fun n => (u (φ n)).charpoly.eval (roots (φ n) i)) atTop
      (𝓝 (A.charpoly.eval (r i))) := by
    simpa [Function.comp_def] using heval.comp hpair
  have hval :
      (fun n => (u (φ n)).charpoly.eval (roots (φ n) i)) = fun _ => 0 :=
    funext hroot
  have hzero : Tendsto
      (fun n => (u (φ n)).charpoly.eval (roots (φ n) i)) atTop (𝓝 (0 : ℂ)) := by
    rw [hval]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hEvalLim hzero

/-- Evaluation of the monic product polynomial associated to a root tuple is
continuous in all tuple coordinates. -/
theorem continuous_rootTuple_product_eval (z : ℂ) :
    Continuous (fun r : Fin d → ℂ => ∏ i : Fin d, (z - r i)) := by
  fun_prop

/-- A compactness limit of multiplicity-preserving root tuples factors the
limiting characteristic polynomial, and hence is itself a complete root
enumeration including algebraic multiplicities. -/
theorem exists_subsequence_limit_enumerating_algebraicSpectrum
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    ∃ (r : Fin d → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Classical.choose
        (exists_algebraicSpectrum_enumeration (u (φ n)))) atTop (𝓝 r) ∧
      (Finset.univ : Finset (Fin d)).val.map r = algebraicSpectrum A := by
  classical
  obtain ⟨r, φ, hφ, hlim, _hroot⟩ :=
    exists_subsequence_limit_tuple_of_algebraicSpectrum u A hu
  refine ⟨r, φ, hφ, hlim, ?_⟩
  have huφ : Tendsto (fun n => u (φ n)) atTop (𝓝 A) :=
    hu.comp hφ.tendsto_atTop
  let roots (n : ℕ) : Fin d → ℂ := Classical.choose
    (exists_algebraicSpectrum_enumeration (u n))
  have hroots (n : ℕ) :
      (Finset.univ : Finset (Fin d)).val.map (roots n) = algebraicSpectrum (u n) :=
    Classical.choose_spec (exists_algebraicSpectrum_enumeration (u n))
  have hfactor (n : ℕ) : (u (φ n)).charpoly =
      (((Finset.univ : Finset (Fin d)).val.map (roots (φ n))).map
        (fun z => Polynomial.X - Polynomial.C z)).prod :=
    charpoly_eq_prod_of_algebraicSpectrum_enumeration (u (φ n)) (roots (φ n))
      (hroots (φ n))
  have heval (z : ℂ) : A.charpoly.eval z = ∏ i : Fin d, (z - r i) := by
    have hchar : Tendsto
        (fun n => (u (φ n)).charpoly.eval z) atTop (𝓝 (A.charpoly.eval z)) := by
      have h := (continuous_charpoly_eval (d := d)).tendsto (A, z)
      have hp := Filter.Tendsto.prodMk_nhds huφ
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z))
      simpa [Function.comp_def] using h.comp hp
    have hprod : Tendsto
        (fun n => ∏ i : Fin d, (z - roots (φ n) i)) atTop (𝓝 (∏ i : Fin d, (z - r i))) := by
      exact (continuous_rootTuple_product_eval (d := d) z).continuousAt.tendsto.comp hlim
    have hfactor_eval (n : ℕ) : (u (φ n)).charpoly.eval z =
        ∏ i : Fin d, (z - roots (φ n) i) := by
      rw [hfactor n, Polynomial.eval_multiset_prod]
      simp [Function.comp_def, List.prod_ofFn]
    have hEq :
        (fun n => (u (φ n)).charpoly.eval z) =
          fun n => ∏ i : Fin d, (z - roots (φ n) i) := funext hfactor_eval
    exact tendsto_nhds_unique (by simpa [hEq] using hchar) hprod
  have hpoly : A.charpoly =
      (((Finset.univ : Finset (Fin d)).val.map r).map
        (fun z => Polynomial.X - Polynomial.C z)).prod := by
    apply Polynomial.funext
    intro z
    rw [heval]
    rw [Polynomial.eval_multiset_prod]
    simp [Function.comp_def, List.prod_ofFn]
  change (Finset.univ : Finset (Fin d)).val.map r = A.charpoly.roots
  rw [hpoly, Polynomial.roots_multiset_prod_X_sub_C]

/-- Every convergent sequence of finite matrices has a subsequence along
which the algebraic root-modulus variance converges to the value at the limit
matrix. The argument retains root multiplicities and uses only the native
finite-dimensional compactness and polynomial factorization results above. -/
theorem exists_subsequence_tendsto_matrixRootModulusVariance
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => matrixRootModulusVariance (u (φ n))) atTop
        (𝓝 (matrixRootModulusVariance A)) := by
  classical
  obtain ⟨r, φ, hφ, hlim, hr⟩ :=
    exists_subsequence_limit_enumerating_algebraicSpectrum u A hu
  let roots (n : ℕ) : Fin d → ℂ := Classical.choose
    (exists_algebraicSpectrum_enumeration (u n))
  have hroots (n : ℕ) :
      (Finset.univ : Finset (Fin d)).val.map (roots n) = algebraicSpectrum (u n) :=
    Classical.choose_spec (exists_algebraicSpectrum_enumeration (u n))
  have htuple : Tendsto
      (fun n => rootTupleModulusVariance (roots (φ n))) atTop
      (𝓝 (rootTupleModulusVariance r)) :=
    (continuous_rootTupleModulusVariance (d := d)).continuousAt.tendsto.comp hlim
  have hEq : (fun n => matrixRootModulusVariance (u (φ n))) =
      fun n => rootTupleModulusVariance (roots (φ n)) := by
    funext n
    exact matrixRootModulusVariance_eq_rootTupleModulusVariance (u (φ n))
      (roots (φ n)) (hroots (φ n))
  rw [matrixRootModulusVariance_eq_rootTupleModulusVariance A r hr]
  exact ⟨φ, hφ, by simpa [hEq] using htuple⟩

/-- The algebraic root-modulus variance of a finite complex matrix is
sequentially continuous. The proof extracts a bad subsequence from a
hypothetical failure of convergence, then applies the multiplicity-preserving
compactness theorem to obtain a further subsequence converging to the required
value. -/
theorem tendsto_matrixRootModulusVariance
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    Tendsto (fun n => matrixRootModulusVariance (u n)) atTop
      (𝓝 (matrixRootModulusVariance A)) := by
  by_contra hconv
  have hnot : ¬ Tendsto (fun n => matrixRootModulusVariance (u n)) atTop
      (𝓝 (matrixRootModulusVariance A)) := hconv
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hfreq : ∃ᶠ n in atTop,
      ¬ dist (matrixRootModulusVariance (u n))
        (matrixRootModulusVariance A) < ε := by
    simpa [Filter.Frequently] using hbad
  obtain ⟨φ, hφ, hbadφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hfar (n : ℕ) : ε ≤ dist (matrixRootModulusVariance (u (φ n)))
      (matrixRootModulusVariance A) := le_of_not_gt (hbadφ n)
  have huφ : Tendsto (fun n => u (φ n)) atTop (𝓝 A) :=
    hu.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hconvψ⟩ :=
    exists_subsequence_tendsto_matrixRootModulusVariance (fun n => u (φ n)) A huφ
  have hclose : ∀ᶠ n in atTop,
      dist (matrixRootModulusVariance (u (φ (ψ n))))
        (matrixRootModulusVariance A) < ε :=
    Metric.tendsto_nhds.mp hconvψ ε hε
  have hfar' : ∀ᶠ n in atTop,
      ¬ dist (matrixRootModulusVariance (u (φ (ψ n))))
        (matrixRootModulusVariance A) < ε :=
    Filter.Eventually.of_forall fun n => not_lt_of_ge (hfar (ψ n))
  rcases (hclose.and hfar').exists with ⟨n, hn⟩
  exact hn.2 hn.1

/-- The matrix root-modulus variance is sequentially continuous, without
choosing a continuous ordering of the roots. -/
theorem seqContinuous_matrixRootModulusVariance :
    SeqContinuous (fun A : Matrix (Fin d) (Fin d) ℂ => matrixRootModulusVariance A) := by
  intro u A hu
  exact tendsto_matrixRootModulusVariance u A hu

/-- The finite-dimensional matrix root-modulus variance is continuous in the
matrix entries. No continuous ordering of roots is chosen; the proof uses the
sequence criterion and the permutation-invariant multiset variance. -/
local instance finiteMatrixSecondCountableTopology :
    SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) := by
  change SecondCountableTopology (Fin d → Fin d → ℂ)
  infer_instance
theorem continuous_matrixRootModulusVariance :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => matrixRootModulusVariance A) := by
  exact (continuous_iff_seqContinuous.mpr
    seqContinuous_matrixRootModulusVariance)

/-- Every convergent matrix sequence has a subsequence along which the sum of
the algebraic root moduli converges to the corresponding sum for the limiting
matrix. Root multiplicities are retained. -/
theorem exists_subsequence_tendsto_matrixRootModulusSum
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => matrixRootModulusSum (u (φ n))) atTop
        (𝓝 (matrixRootModulusSum A)) := by
  classical
  obtain ⟨r, φ, hφ, hlim, hr⟩ :=
    exists_subsequence_limit_enumerating_algebraicSpectrum u A hu
  let roots (n : ℕ) : Fin d → ℂ := Classical.choose
    (exists_algebraicSpectrum_enumeration (u n))
  have hroots (n : ℕ) :
      (Finset.univ : Finset (Fin d)).val.map (roots n) = algebraicSpectrum (u n) :=
    Classical.choose_spec (exists_algebraicSpectrum_enumeration (u n))
  have htuple : Tendsto (fun n => rootTupleModulusSum (roots (φ n))) atTop
      (𝓝 (rootTupleModulusSum r)) :=
    (continuous_rootTupleModulusSum (d := d)).continuousAt.tendsto.comp hlim
  have hEq : (fun n => matrixRootModulusSum (u (φ n))) =
      fun n => rootTupleModulusSum (roots (φ n)) := by
    funext n
    exact matrixRootModulusSum_eq_rootTupleModulusSum (u (φ n))
      (roots (φ n)) (hroots (φ n))
  rw [matrixRootModulusSum_eq_rootTupleModulusSum A r hr]
  exact ⟨φ, hφ, by simpa [hEq] using htuple⟩

/-- The total algebraic root-modulus sum of a finite matrix is continuous.
The proof never chooses a continuous global ordering of roots. -/
theorem tendsto_matrixRootModulusSum
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    Tendsto (fun n => matrixRootModulusSum (u n)) atTop
      (𝓝 (matrixRootModulusSum A)) := by
  by_contra hconv
  have hnot : ¬ Tendsto (fun n => matrixRootModulusSum (u n)) atTop
      (𝓝 (matrixRootModulusSum A)) := hconv
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hfreq : ∃ᶠ n in atTop,
      ¬ dist (matrixRootModulusSum (u n)) (matrixRootModulusSum A) < ε := by
    simpa [Filter.Frequently] using hbad
  obtain ⟨φ, hφ, hbadφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hfar (n : ℕ) : ε ≤ dist (matrixRootModulusSum (u (φ n)))
      (matrixRootModulusSum A) := le_of_not_gt (hbadφ n)
  have huφ : Tendsto (fun n => u (φ n)) atTop (𝓝 A) :=
    hu.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hconvψ⟩ :=
    exists_subsequence_tendsto_matrixRootModulusSum (fun n => u (φ n)) A huφ
  have hclose : ∀ᶠ n in atTop,
      dist (matrixRootModulusSum (u (φ (ψ n)))) (matrixRootModulusSum A) < ε :=
    Metric.tendsto_nhds.mp hconvψ ε hε
  have hfar' : ∀ᶠ n in atTop,
      ¬ dist (matrixRootModulusSum (u (φ (ψ n)))) (matrixRootModulusSum A) < ε :=
    Filter.Eventually.of_forall fun n => not_lt_of_ge (hfar (ψ n))
  rcases (hclose.and hfar').exists with ⟨n, hn⟩
  exact hn.2 hn.1

theorem seqContinuous_matrixRootModulusSum :
    SeqContinuous (fun A : Matrix (Fin d) (Fin d) ℂ => matrixRootModulusSum A) := by
  intro u A hu
  exact tendsto_matrixRootModulusSum u A hu

theorem continuous_matrixRootModulusSum :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => matrixRootModulusSum A) := by
  exact (continuous_iff_seqContinuous.mpr seqContinuous_matrixRootModulusSum)

theorem measurable_matrixRootModulusSum :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℂ => matrixRootModulusSum A) :=
  continuous_matrixRootModulusSum.measurable

theorem measurable_matrixRootModulusVariance :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℂ => matrixRootModulusVariance A) :=
  continuous_matrixRootModulusVariance.measurable

/-- Root-square sums converge along a subsequence by enumerating the full
root multiset with multiplicity and using compactness of the common root
bound. -/
theorem exists_subsequence_tendsto_matrixRootModulusSquareSum
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => matrixRootModulusSquareSum (u (φ n))) atTop
        (𝓝 (matrixRootModulusSquareSum A)) := by
  classical
  obtain ⟨r, φ, hφ, hlim, hr⟩ :=
    exists_subsequence_limit_enumerating_algebraicSpectrum u A hu
  let roots (n : ℕ) : Fin d → ℂ := Classical.choose
    (exists_algebraicSpectrum_enumeration (u n))
  have hroots (n : ℕ) :
      (Finset.univ : Finset (Fin d)).val.map (roots n) = algebraicSpectrum (u n) :=
    Classical.choose_spec (exists_algebraicSpectrum_enumeration (u n))
  have htuple : Tendsto (fun n => rootTupleModulusSquareSum (roots (φ n))) atTop
      (𝓝 (rootTupleModulusSquareSum r)) :=
    (continuous_rootTupleModulusSquareSum (d := d)).continuousAt.tendsto.comp hlim
  have hEq : (fun n => matrixRootModulusSquareSum (u (φ n))) =
      fun n => rootTupleModulusSquareSum (roots (φ n)) := by
    funext n
    exact matrixRootModulusSquareSum_eq_rootTupleModulusSquareSum (u (φ n))
      (roots (φ n)) (hroots (φ n))
  rw [matrixRootModulusSquareSum_eq_rootTupleModulusSquareSum A r hr]
  exact ⟨φ, hφ, by simpa [hEq] using htuple⟩

/-- The algebraic second root-modulus moment is sequentially continuous. -/
theorem tendsto_matrixRootModulusSquareSum
    (u : ℕ → Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hu : Tendsto u atTop (𝓝 A)) :
    Tendsto (fun n => matrixRootModulusSquareSum (u n)) atTop
      (𝓝 (matrixRootModulusSquareSum A)) := by
  by_contra hconv
  have hnot : ¬ Tendsto (fun n => matrixRootModulusSquareSum (u n)) atTop
      (𝓝 (matrixRootModulusSquareSum A)) := hconv
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hfreq : ∃ᶠ n in atTop,
      ¬ dist (matrixRootModulusSquareSum (u n))
        (matrixRootModulusSquareSum A) < ε := by
    simpa [Filter.Frequently] using hbad
  obtain ⟨φ, hφ, hbadφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hfar (n : ℕ) : ε ≤ dist (matrixRootModulusSquareSum (u (φ n)))
      (matrixRootModulusSquareSum A) := le_of_not_gt (hbadφ n)
  have huφ : Tendsto (fun n => u (φ n)) atTop (𝓝 A) := hu.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hconvψ⟩ :=
    exists_subsequence_tendsto_matrixRootModulusSquareSum (fun n => u (φ n)) A huφ
  have hclose : ∀ᶠ n in atTop,
      dist (matrixRootModulusSquareSum (u (φ (ψ n))))
        (matrixRootModulusSquareSum A) < ε := Metric.tendsto_nhds.mp hconvψ ε hε
  have hfar' : ∀ᶠ n in atTop,
      ¬ dist (matrixRootModulusSquareSum (u (φ (ψ n))))
        (matrixRootModulusSquareSum A) < ε :=
    Filter.Eventually.of_forall fun n => not_lt_of_ge (hfar (ψ n))
  rcases (hclose.and hfar').exists with ⟨n, hn⟩
  exact hn.2 hn.1

theorem seqContinuous_matrixRootModulusSquareSum :
    SeqContinuous (fun A : Matrix (Fin d) (Fin d) ℂ => matrixRootModulusSquareSum A) := by
  intro u A hu
  exact tendsto_matrixRootModulusSquareSum u A hu

theorem continuous_matrixRootModulusSquareSum :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => matrixRootModulusSquareSum A) := by
  exact continuous_iff_seqContinuous.mpr seqContinuous_matrixRootModulusSquareSum

theorem measurable_matrixRootModulusSquareSum :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℂ => matrixRootModulusSquareSum A) :=
  continuous_matrixRootModulusSquareSum.measurable

end InfoGeometry.CausalFermion
