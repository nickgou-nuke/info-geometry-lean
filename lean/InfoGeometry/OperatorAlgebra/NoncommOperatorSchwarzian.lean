module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Noncommutative Ovsienko–Tabachnikov Operator Schwarzian & Virasoro Projective Connection

Authors: InfoGeometry Engine Contributors

Formalizes the exact noncommutative operator Schwarzian derivative `S_nc(W) = P_W' - (1/2) P_W^2`
(`P_W = (W')⁻¹ W''`) over any real associative algebra `[Ring B] [Algebra ℝ B]`:
1. Equivalence between the Riccati logarithmic-acceleration form `P' - (1/2) P^2` and the
   3-jet formula `W'⁻¹ W''' - (3/2) (W'⁻¹ W'')^2` (`noncommSchwarzian_eq_jet`).
2. Exact similarity conjugation under noncommutative fractional-linear (Möbius) transformations
   `V = (A W + B_0)(C W + D)⁻¹` with `J = C W + D`:
   `S_nc(M · W) = J S_nc(W) J⁻¹`, via the Riccati cross-term cancellation (`J'' = J' P_W`).
3. Möbius annihilation (`noncommSchwarzian_mobius_linear_zero`) and cyclic trace invariance
   (`trace_noncommSchwarzian_mobius_invariant`).
4. Virasoro projective-connection transformation under scalar reparametrization `W ∘ φ`
   (`noncommSchwarzian_reparam`).
-/

namespace InfoGeometry.OperatorAlgebra.NoncommOperatorSchwarzian

noncomputable section

section NoncommSchwarzian

variable {B : Type*} [Ring B] [Algebra ℝ B]

/-- Noncommutative Schwarzian in Riccati logarithmic-acceleration coordinates `P = (W')⁻¹ W''`:
`S_nc(W) = P' - (1 / 2) • (P * P)`. -/
def noncommSchwarzian (P P' : B) : B :=
  P' - (1 / 2 : ℝ) • (P * P)

/-- Noncommutative Schwarzian directly in 3-jet coordinates `(W'⁻¹, W'', W''')`:
`W'⁻¹ W''' - (3 / 2) • ((W'⁻¹ W'') * (W'⁻¹ W''))`. -/
def noncommSchwarzianJet (W1inv W2 W3 : B) : B :=
  W1inv * W3 - (3 / 2 : ℝ) • ((W1inv * W2) * (W1inv * W2))

/-- Riccati logarithmic acceleration `P' - (1/2) P^2` equals the 3-jet operator Schwarzian. -/
theorem noncommSchwarzian_eq_jet (W1inv W2 W3 P P' : B)
    (hP : P = W1inv * W2)
    (hP' : P' = -(W1inv * W2 * W1inv * W2) + W1inv * W3) :
    noncommSchwarzian P P' = noncommSchwarzianJet W1inv W2 W3 := by
  dsimp [noncommSchwarzian, noncommSchwarzianJet]
  rw [hP, hP']
  have hhalf : (1 / 2 : ℝ) • ((W1inv * W2) * (W1inv * W2)) + (W1inv * W2) * (W1inv * W2) =
      (3 / 2 : ℝ) • ((W1inv * W2) * (W1inv * W2)) := by
    calc
      (1 / 2 : ℝ) • ((W1inv * W2) * (W1inv * W2)) + (W1inv * W2) * (W1inv * W2)
          = (1 / 2 : ℝ) • ((W1inv * W2) * (W1inv * W2)) +
              (1 : ℝ) • ((W1inv * W2) * (W1inv * W2)) := by rw [one_smul]
      _ = ((1 / 2 : ℝ) + 1) • ((W1inv * W2) * (W1inv * W2)) := (add_smul _ _ _).symm
      _ = (3 / 2 : ℝ) • ((W1inv * W2) * (W1inv * W2)) := by norm_num
  have hassoc : W1inv * W2 * W1inv * W2 = (W1inv * W2) * (W1inv * W2) := by
    simp only [mul_assoc]
  rw [hassoc]
  calc
    (-(W1inv * W2 * (W1inv * W2)) + W1inv * W3) -
        (1 / 2 : ℝ) • (W1inv * W2 * (W1inv * W2))
        = W1inv * W3 -
            ((1 / 2 : ℝ) • (W1inv * W2 * (W1inv * W2)) +
              W1inv * W2 * (W1inv * W2)) := by abel
    _ = W1inv * W3 - (3 / 2 : ℝ) • (W1inv * W2 * (W1inv * W2)) := by rw [hhalf]

omit [Algebra ℝ B] in
omit [Algebra ℝ B] in
private lemma conj_sq {J Jinv X : B} (hJinv : Jinv * J = 1) :
    (J * X * Jinv) * (J * X * Jinv) = J * (X * X) * Jinv := by
  calc
    (J * X * Jinv) * (J * X * Jinv)
        = J * X * (Jinv * J) * X * Jinv := by simp only [mul_assoc]
    _ = J * X * 1 * X * Jinv := by rw [hJinv]
    _ = J * (X * X) * Jinv := by simp only [mul_one, mul_assoc]

private lemma half_smul_two (x : B) : (1 / 2 : ℝ) • ((2 : ℝ) • x) = x := by
  rw [smul_smul]; norm_num

private lemma two_smul_add_sub_self (x : B) : x - (2 : ℝ) • x = -x := by
  rw [two_smul]; abel

/-- **Exact Riccati Similarity Conjugation Law**:
Under noncommutative Möbius action `V = (A W + B_0)(C W + D)⁻¹` (`J = C W + D`), the Riccati
cross-terms cancel identically via `J'' = J' P_W`, yielding
`S_nc(M · W) = J S_nc(W) J⁻¹`. -/
theorem noncommSchwarzian_mobius_conj
    (J Jinv J' J'' P_W P_W' P_V P_V' : B)
    (hJinv : Jinv * J = 1)
    (hJJ : J'' = J' * P_W)
    (hPV : P_V = J * P_W * Jinv - (2 : ℝ) • (J' * Jinv))
    (hPV' : P_V' =
      J' * P_W * Jinv + J * P_W' * Jinv - (J * P_W * Jinv) * (J' * Jinv) -
        (2 : ℝ) • (J'' * Jinv) + (2 : ℝ) • ((J' * Jinv) * (J' * Jinv))) :
    noncommSchwarzian P_V P_V' = J * noncommSchwarzian P_W P_W' * Jinv := by
  dsimp [noncommSchwarzian]
  set K : B := J' * Jinv
  set Q : B := J * P_W * Jinv
  have hKQ : J'' * Jinv = K * Q := by
    calc
      J'' * Jinv = (J' * P_W) * Jinv := by rw [hJJ]
      _ = J' * (1 * P_W) * Jinv := by rw [one_mul]
      _ = J' * ((Jinv * J) * P_W) * Jinv := by rw [hJinv]
      _ = (J' * Jinv) * (J * P_W * Jinv) := by simp only [mul_assoc]
  have hJ'P : J' * P_W * Jinv = K * Q := by
    calc
      J' * P_W * Jinv = J' * ((Jinv * J) * P_W) * Jinv := by rw [hJinv, one_mul]
      _ = K * Q := by simp only [K, Q, mul_assoc]
  have hPV'_simp :
      P_V' = J * P_W' * Jinv - Q * K - K * Q + (2 : ℝ) • (K * K) := by
    rw [hPV', hJ'P, hKQ, two_smul]
    abel
  have hPV2 :
      P_V * P_V = Q * Q - (2 : ℝ) • (Q * K) - (2 : ℝ) • (K * Q) + (4 : ℝ) • (K * K) := by
    rw [hPV]
    have h4 : (2 : ℝ) • K * ((2 : ℝ) • K) = (4 : ℝ) • (K * K) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
    calc
      (Q - (2 : ℝ) • K) * (Q - (2 : ℝ) • K)
          = Q * Q - Q * ((2 : ℝ) • K) - ((2 : ℝ) • K) * Q + ((2 : ℝ) • K) * ((2 : ℝ) • K) := by
            rw [sub_mul, mul_sub, mul_sub]
            abel
      _ = Q * Q - (2 : ℝ) • (Q * K) - (2 : ℝ) • (K * Q) + (4 : ℝ) • (K * K) := by
            rw [mul_smul_comm, smul_mul_assoc, h4]
  have hhalf_PV2 :
      (1 / 2 : ℝ) • (P_V * P_V) =
        (1 / 2 : ℝ) • (Q * Q) - Q * K - K * Q + (2 : ℝ) • (K * K) := by
    rw [hPV2, smul_add, smul_sub, smul_sub, half_smul_two, half_smul_two]
    have h42 : (1 / 2 : ℝ) • ((4 : ℝ) • (K * K)) = (2 : ℝ) • (K * K) := by
      rw [smul_smul]; norm_num
    rw [h42]
  have hQQ : Q * Q = J * (P_W * P_W) * Jinv := conj_sq hJinv
  rw [hPV'_simp, hhalf_PV2, hQQ]
  have hrhs :
      J * (P_W' - (1 / 2 : ℝ) • (P_W * P_W)) * Jinv =
        J * P_W' * Jinv - (1 / 2 : ℝ) • (J * (P_W * P_W) * Jinv) := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [hrhs]
  abel

/-- Exact Möbius annihilation: when `W` has vanishing acceleration (`P_W = 0`, `P_W' = 0`),
every noncommutative Möbius image `V = M · W` has identically zero Schwarzian `S_nc(V) = 0`. -/
theorem noncommSchwarzian_mobius_linear_zero
    (J Jinv J' J'' P_V P_V' : B)
    (hJinv : Jinv * J = 1)
    (hJJ : J'' = J' * 0)
    (hPV : P_V = J * 0 * Jinv - (2 : ℝ) • (J' * Jinv))
    (hPV' : P_V' =
      J' * 0 * Jinv + J * 0 * Jinv - (J * 0 * Jinv) * (J' * Jinv) -
        (2 : ℝ) • (J'' * Jinv) + (2 : ℝ) • ((J' * Jinv) * (J' * Jinv))) :
    noncommSchwarzian P_V P_V' = 0 := by
  have h := noncommSchwarzian_mobius_conj J Jinv J' J'' 0 0 P_V P_V' hJinv hJJ hPV hPV'
  simpa [noncommSchwarzian] using h

/-- Cyclic trace invariance of `S_nc` under Möbius conjugation `J S J⁻¹`. -/
theorem trace_noncommSchwarzian_mobius_invariant
    (τ : B →+ ℝ) (htrace : ∀ x y : B, τ (x * y) = τ (y * x))
    (J Jinv J' J'' P_W P_W' P_V P_V' : B)
    (hJinv : Jinv * J = 1)
    (hJJ : J'' = J' * P_W)
    (hPV : P_V = J * P_W * Jinv - (2 : ℝ) • (J' * Jinv))
    (hPV' : P_V' =
      J' * P_W * Jinv + J * P_W' * Jinv - (J * P_W * Jinv) * (J' * Jinv) -
        (2 : ℝ) • (J'' * Jinv) + (2 : ℝ) • ((J' * Jinv) * (J' * Jinv))) :
    τ (noncommSchwarzian P_V P_V') = τ (noncommSchwarzian P_W P_W') := by
  rw [noncommSchwarzian_mobius_conj J Jinv J' J'' P_W P_W' P_V P_V' hJinv hJJ hPV hPV']
  calc
    τ (J * noncommSchwarzian P_W P_W' * Jinv)
        = τ (Jinv * (J * noncommSchwarzian P_W P_W')) := htrace _ _
    _ = τ ((Jinv * J) * noncommSchwarzian P_W P_W') := by rw [mul_assoc]
    _ = τ (noncommSchwarzian P_W P_W') := by rw [hJinv, one_mul]

/-- **Virasoro Projective Connection Law**: under scalar reparametrization `t ↦ φ(t)` (`φ' ≠ 0`),
`S_nc(W ∘ φ) = (φ')^2 • S_nc(W) + S_scalar(φ) • 1`. -/
theorem noncommSchwarzian_reparam
    (P_W P_W' P_comp P_comp' : B) (φ1 φ2 φ3 : ℝ) (hφ1 : φ1 ≠ 0)
    (hPc : P_comp = φ1 • P_W + (φ2 / φ1) • (1 : B))
    (hPc' : P_comp' =
      (φ1 ^ 2) • P_W' + φ2 • P_W + (φ3 / φ1 - (φ2 / φ1) ^ 2) • (1 : B)) :
    noncommSchwarzian P_comp P_comp' =
      (φ1 ^ 2) • noncommSchwarzian P_W P_W' +
        (φ3 / φ1 - (3 / 2 : ℝ) * (φ2 / φ1) ^ 2) • (1 : B) := by
  dsimp [noncommSchwarzian]
  set c : ℝ := φ2 / φ1
  have hφ1c : φ1 * c = φ2 := mul_div_cancel₀ φ2 hφ1
  have hPc2 :
      P_comp * P_comp =
        (φ1 ^ 2) • (P_W * P_W) + (2 * φ2) • P_W + (c ^ 2) • (1 : B) := by
    rw [hPc]
    have h11 : (φ1 • P_W) * (φ1 • P_W) = (φ1 ^ 2) • (P_W * P_W) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]
    have h12 : (φ1 • P_W) * (c • (1 : B)) = φ2 • P_W := by
      rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, hφ1c]
    have h21 : (c • (1 : B)) * (φ1 • P_W) = φ2 • P_W := by
      rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_comm, hφ1c]
    have h22 : (c • (1 : B)) * (c • (1 : B)) = (c ^ 2) • (1 : B) := by
      rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← sq]
    calc
      (φ1 • P_W + c • (1 : B)) * (φ1 • P_W + c • (1 : B))
          = (φ1 • P_W) * (φ1 • P_W) + (φ1 • P_W) * (c • (1 : B)) +
              (c • (1 : B)) * (φ1 • P_W) + (c • (1 : B)) * (c • (1 : B)) := by
            rw [add_mul, mul_add, mul_add]
            abel
      _ = (φ1 ^ 2) • (P_W * P_W) + (φ2 • P_W + φ2 • P_W) + (c ^ 2) • (1 : B) := by
            rw [h11, h12, h21, h22]; abel
      _ = (φ1 ^ 2) • (P_W * P_W) + (2 * φ2) • P_W + (c ^ 2) • (1 : B) := by
            rw [← add_smul, show φ2 + φ2 = 2 * φ2 by ring]
  have hhalf_Pc2 :
      (1 / 2 : ℝ) • (P_comp * P_comp) =
        ((1 / 2 : ℝ) * φ1 ^ 2) • (P_W * P_W) + φ2 • P_W + ((1 / 2 : ℝ) * c ^ 2) • (1 : B) := by
    rw [hPc2, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      show (1 / 2 : ℝ) * (2 * φ2) = φ2 by ring]
  rw [hPc', hhalf_Pc2, smul_sub, smul_smul, mul_comm (φ1 ^ 2) (1 / 2 : ℝ)]
  have hscalar :
      (φ3 / φ1 - c ^ 2) • (1 : B) - ((1 / 2 : ℝ) * c ^ 2) • (1 : B) =
        (φ3 / φ1 - (3 / 2 : ℝ) * c ^ 2) • (1 : B) := by
    rw [← sub_smul]
    congr 1
    ring
  calc
    ((φ1 ^ 2) • P_W' + φ2 • P_W + (φ3 / φ1 - c ^ 2) • (1 : B)) -
        (((1 / 2 : ℝ) * φ1 ^ 2) • (P_W * P_W) + φ2 • P_W + ((1 / 2 : ℝ) * c ^ 2) • (1 : B))
        = ((φ1 ^ 2) • P_W' - ((1 / 2 : ℝ) * φ1 ^ 2) • (P_W * P_W)) +
            ((φ3 / φ1 - c ^ 2) • (1 : B) - ((1 / 2 : ℝ) * c ^ 2) • (1 : B)) := by abel
    _ = ((φ1 ^ 2) • P_W' - ((1 / 2 : ℝ) * φ1 ^ 2) • (P_W * P_W)) +
          (φ3 / φ1 - (3 / 2 : ℝ) * c ^ 2) • (1 : B) := by rw [hscalar]

end NoncommSchwarzian

end

end InfoGeometry.OperatorAlgebra.NoncommOperatorSchwarzian
