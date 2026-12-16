/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-!
# Finite Heisenberg Group Extension and Operator-Basis Representation

Formalizes Priority 5 of the quotient-preserving structure programme:
1. Finite Heisenberg group `Heis d` on `ZMod d × ZMod d × ZMod d` with
   multiplication `(x, z, t) * (x', z', t') = (x + x', z + z', t + t' + x * z')`,
   requiring no division by `2` and having commutator `(0, 0, x * z' - x' * z)`.
2. Exact central extension `0 → ZMod d → Heis d → ZMod d × ZMod d → 0`.
3. Shift-clock unitary-style representation `rep ω : Heis d →* Matrix (ZMod d) (ZMod d) ℂ`
   for a primitive `d`-th root of unity `ω : ℂ`.
4. Hilbert–Schmidt trace orthogonality of the `d^2` displacement operators
   `disp ω (x, z) := rep ω ⟨x, z, 0⟩`, implying `LinearIndependent ℂ (disp ω)`.
-/

namespace InfoGeometry.Algebraic.FiniteHeisenbergRepresentation

open Matrix
open scoped BigOperators

/-- Coordinates of the finite Heisenberg central extension of `(ZMod d)²` by `ZMod d`. -/
@[ext]
structure Heis (d : ℕ) where
  x : ZMod d
  z : ZMod d
  t : ZMod d
  deriving DecidableEq

namespace Heis

variable {d : ℕ}

instance : Mul (Heis d) :=
  ⟨fun g h => ⟨g.x + h.x, g.z + h.z, g.t + h.t + g.x * h.z⟩⟩

instance : One (Heis d) :=
  ⟨⟨0, 0, 0⟩⟩

instance : Inv (Heis d) :=
  ⟨fun g => ⟨-g.x, -g.z, -g.t + g.x * g.z⟩⟩

private theorem mul_def (g h : Heis d) :
    g * h = ⟨g.x + h.x, g.z + h.z, g.t + h.t + g.x * h.z⟩ := rfl

private theorem one_def : (1 : Heis d) = ⟨0, 0, 0⟩ := rfl

private theorem inv_def (g : Heis d) : g⁻¹ = ⟨-g.x, -g.z, -g.t + g.x * g.z⟩ := rfl

instance : Group (Heis d) where
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc g h k := by
    ext <;> dsimp only [mul_def] <;> ring
  one_mul g := by
    ext <;> dsimp only [mul_def, one_def] <;> ring
  mul_one g := by
    ext <;> dsimp only [mul_def, one_def] <;> ring
  inv_mul_cancel g := by
    ext <;> dsimp only [mul_def, inv_def, one_def] <;> ring

/-- Exact Heisenberg group commutator `(g * h * g⁻¹ * h⁻¹)` without dividing by `2`. -/
theorem commutator_eq (g h : Heis d) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, 0, g.x * h.z - h.x * g.z⟩ := by
  ext <;> dsimp only [mul_def, inv_def] <;> ring

/-- Central embedding `t ↦ (0, 0, t)` of `ZMod d` into `Heis d`. -/
def center (d : ℕ) : Multiplicative (ZMod d) →* Heis d where
  toFun t := ⟨0, 0, t.toAdd⟩
  map_one' := rfl
  map_mul' a b := by
    ext <;> dsimp only [mul_def, toAdd_mul] <;> ring

theorem center_injective (d : ℕ) : Function.Injective (center d) := by
  intro a b hab
  have ht := congrArg Heis.t hab
  exact Multiplicative.toAdd.injective ht

/-- Quotient projection `(x, z, t) ↦ (x, z)` onto additive `ZMod d × ZMod d`. -/
def proj (d : ℕ) : Heis d →* Multiplicative (ZMod d × ZMod d) where
  toFun g := Multiplicative.ofAdd (g.x, g.z)
  map_one' := rfl
  map_mul' g h := by
    dsimp only [mul_def]
    rfl

theorem proj_surjective (d : ℕ) : Function.Surjective (proj d) := by
  intro p
  refine ⟨⟨p.toAdd.1, p.toAdd.2, 0⟩, ?_⟩
  rfl

/-- Exactness at the middle term: `ker proj = range center`. -/
theorem ker_proj_eq_range_center (d : ℕ) (g : Heis d) :
    g ∈ (proj d).ker ↔ g ∈ Set.range (center d) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    have hp : (g.x, g.z) = (0, 0) := Multiplicative.ofAdd.injective hg
    refine ⟨Multiplicative.ofAdd g.t, ?_⟩
    ext
    · exact (congrArg Prod.fst hp).symm
    · exact (congrArg Prod.snd hp).symm
    · rfl
  · rintro ⟨t, rfl⟩
    rfl

end Heis

private theorem pow_val_cast {d : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω d) (hd : 0 < d) (n : ℕ) :
    ω ^ ((n : ZMod d).val) = ω ^ n := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]

section Representation

variable {d : ℕ} [NeZero d]

private theorem pow_val_add {ω : ℂ} (hω : IsPrimitiveRoot ω d) (a b : ZMod d) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  have hab : ((a.val + b.val : ℕ) : ZMod d) = a + b := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hab, pow_val_cast hω (NeZero.pos d) (a.val + b.val), pow_add]

private theorem pow_val_mul {ω : ℂ} (hω : IsPrimitiveRoot ω d) (a b : ZMod d) :
    ω ^ (a * b).val = ω ^ (a.val * b.val) := by
  have hab : ((a.val * b.val : ℕ) : ZMod d) = a * b := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hab, pow_val_cast hω (NeZero.pos d) (a.val * b.val)]

private theorem norm_sq_root_eq_one {ω : ℂ} (hω : IsPrimitiveRoot ω d) :
    star ω * ω = 1 := by
  have hd : 0 < d := NeZero.pos d
  have hpow : (Complex.normSq ω) ^ d = 1 := by
    rw [← map_pow, hω.pow_eq_one, map_one]
  have hsq : Complex.normSq ω = 1 := by
    rcases lt_trichotomy (Complex.normSq ω) 1 with hlt | heq | hgt
    · exact absurd hpow (pow_lt_one₀ (Complex.normSq_nonneg ω) hlt hd.ne').ne
    · exact heq
    · exact absurd hpow (one_lt_pow₀ hgt hd.ne').ne'
  have hmul : ω * star ω = (Complex.normSq ω : ℂ) := Complex.mul_conj ω
  rw [hsq, Complex.ofReal_one, mul_comm] at hmul
  exact hmul

private theorem star_pow_val_mul_pow_val {ω : ℂ} (hω : IsPrimitiveRoot ω d)
    (x x' j : ZMod d) :
    star (ω ^ (x * j).val) * ω ^ (x' * j).val = ω ^ ((x' - x) * j).val := by
  have hstar_mul : star (ω ^ (x * j).val) * ω ^ (x * j).val = 1 := by
    rw [star_pow, ← mul_pow, norm_sq_root_eq_one hω, one_pow]
  have hadd : ω ^ (x * j).val * ω ^ ((x' - x) * j).val = ω ^ (x' * j).val := by
    rw [← pow_val_add hω]
    have hx : x * j + (x' - x) * j = x' * j := by ring
    rw [hx]
  calc
    star (ω ^ (x * j).val) * ω ^ (x' * j).val
        = star (ω ^ (x * j).val) * (ω ^ (x * j).val * ω ^ ((x' - x) * j).val) := by
            rw [hadd]
    _ = (star (ω ^ (x * j).val) * ω ^ (x * j).val) * ω ^ ((x' - x) * j).val := by
            rw [mul_assoc]
    _ = ω ^ ((x' - x) * j).val := by rw [hstar_mul, one_mul]

/-- Shift permutation matrix `X_z`: `(X_z)_{i,j} = δ_{i, j + z}`. -/
def shiftX (d : ℕ) [NeZero d] (z : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun i j => if i = j + z then 1 else 0

/-- Clock diagonal matrix `Z_x`: `(Z_x)_{j,j} = ω^{x j}`. -/
def clockZ (ω : ℂ) (x : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal fun j => ω ^ (x * j).val

theorem shiftX_mul (z z' : ZMod d) :
    shiftX d z * shiftX d z' = shiftX d (z + z') := by
  ext i j
  simp only [shiftX, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (j + z')]
  · have hadd : j + z' + z = j + (z + z') := by ring
    simp only [hadd, ↓reduceIte]
  · intro k _ hne
    simp only [hne, ↓reduceIte]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

theorem clockZ_mul {ω : ℂ} (hω : IsPrimitiveRoot ω d) (x x' : ZMod d) :
    clockZ ω x * clockZ ω x' = clockZ ω (x + x') := by
  rw [clockZ, clockZ, clockZ, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext j
  rw [← pow_val_add hω, add_mul]

/-- Fundamental Weyl commutation `Z_x X_{z'} = ω^{x z'} X_{z'} Z_x`. -/
theorem clockZ_mul_shiftX {ω : ℂ} (hω : IsPrimitiveRoot ω d) (x z' : ZMod d) :
    clockZ ω x * shiftX d z' = ω ^ (x * z').val • (shiftX d z' * clockZ ω x) := by
  ext i j
  simp only [clockZ, shiftX, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply]
  by_cases h : i = j + z'
  · subst h
    simp only [↓reduceIte, mul_one, one_mul, ← pow_val_add hω]
    have hmul : x * (j + z') = x * z' + x * j := by ring
    rw [hmul]
  · simp only [h, ↓reduceIte, mul_zero, zero_mul]

/-- Explicit matrix representation `rep ω (x, z, t) := ω^t • (X_z * Z_x)`. -/
def rep (ω : ℂ) (g : Heis d) : Matrix (ZMod d) (ZMod d) ℂ :=
  ω ^ g.t.val • (shiftX d g.z * clockZ ω g.x)

theorem rep_is_hom {ω : ℂ} (hω : IsPrimitiveRoot ω d) :
    ∀ g h : Heis d, rep ω (g * h) = rep ω g * rep ω h := by
  intro g h
  dsimp only [rep, Heis.mul_def]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcore : shiftX d g.z * clockZ ω g.x * (shiftX d h.z * clockZ ω h.x) =
      ω ^ (g.x * h.z).val • (shiftX d (g.z + h.z) * clockZ ω (g.x + h.x)) := by
    calc
      shiftX d g.z * clockZ ω g.x * (shiftX d h.z * clockZ ω h.x)
          = shiftX d g.z * (clockZ ω g.x * shiftX d h.z) * clockZ ω h.x := by
              simp only [Matrix.mul_assoc]
      _ = shiftX d g.z * (ω ^ (g.x * h.z).val • (shiftX d h.z * clockZ ω g.x)) * clockZ ω h.x := by
              rw [clockZ_mul_shiftX hω]
      _ = ω ^ (g.x * h.z).val •
            ((shiftX d g.z * shiftX d h.z) * (clockZ ω g.x * clockZ ω h.x)) := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
              simp only [Matrix.mul_assoc]
      _ = ω ^ (g.x * h.z).val • (shiftX d (g.z + h.z) * clockZ ω (g.x + h.x)) := by
              rw [shiftX_mul, clockZ_mul hω]
  rw [hcore, smul_smul]
  apply congrArg (fun c : ℂ => c • (shiftX d (g.z + h.z) * clockZ ω (g.x + h.x)))
  rw [pow_val_add hω, pow_val_add hω]

theorem rep_one (ω : ℂ) : rep ω (1 : Heis d) = 1 := by
  ext i j
  simp only [rep, Heis.one_def, ZMod.val_zero, pow_zero, one_smul, shiftX, clockZ,
    Matrix.mul_diagonal, Matrix.of_apply, zero_mul, add_zero, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one]
  · simp only [h, ↓reduceIte, zero_mul]

/-- The finite Heisenberg representation as a `MonoidHom`. -/
def repHom {ω : ℂ} (hω : IsPrimitiveRoot ω d) :
    Heis d →* Matrix (ZMod d) (ZMod d) ℂ where
  toFun := rep ω
  map_one' := rep_one ω
  map_mul' := rep_is_hom hω

/-- The `d^2` displacement operators indexed by `ZMod d × ZMod d`. -/
def disp (ω : ℂ) (p : ZMod d × ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  rep ω ⟨p.1, p.2, 0⟩

private theorem disp_apply (ω : ℂ) (p : ZMod d × ZMod d) (i j : ZMod d) :
    disp ω p i j = if i = j + p.2 then ω ^ (p.1 * j).val else 0 := by
  simp only [disp, rep, ZMod.val_zero, pow_zero, one_smul, shiftX, clockZ,
    Matrix.mul_diagonal, Matrix.of_apply]
  by_cases h : i = j + p.2
  · simp only [h, ↓reduceIte, one_mul]
  · simp only [h, ↓reduceIte, zero_mul]

private theorem geom_sum_mul (u : ℂ) :
    ∀ n : ℕ, (u - 1) * (∑ k ∈ Finset.range n, u ^ k) = u ^ n - 1
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_sum_mul u n, pow_succ]
    ring

private theorem sum_root_zmod {ω : ℂ} (hω : IsPrimitiveRoot ω d) (x : ZMod d) :
    (∑ j : ZMod d, ω ^ (x * j).val) = if x = 0 then (d : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_mul, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hx, ↓reduceIte]
    have hpow : ∀ j : ZMod d, ω ^ (x * j).val = (ω ^ x.val) ^ j.val := fun j => by
      rw [pow_val_mul hω, pow_mul]
    simp_rw [hpow]
    set u : ℂ := ω ^ x.val
    have hu_ne : u ≠ 1 := by
      intro hu
      have hdvd : d ∣ x.val := hω.dvd_of_pow_eq_one x.val hu
      have hlt : x.val < d := ZMod.val_lt x
      have hpos : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact hx ((ZMod.val_eq_zero x).mp hpos)
    have hu_pow : u ^ d = 1 := by
      dsimp only [u]
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have hsum_val : (∑ j : ZMod d, u ^ j.val) = ∑ k ∈ Finset.range d, u ^ k := by
      refine Finset.sum_bij (fun j _ => j.val)
        (fun j _ => Finset.mem_range.mpr (ZMod.val_lt j))
        (fun a _ b _ hab => ZMod.val_injective d hab)
        (fun k hk => ⟨(k : ZMod d), Finset.mem_univ _, by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]⟩)
        (fun _ _ => rfl)
    rw [hsum_val]
    have hgeom : (u - 1) * (∑ k ∈ Finset.range d, u ^ k) = u ^ d - 1 :=
      geom_sum_mul u d
    rw [hu_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hu_ne)

/-- Hilbert–Schmidt trace orthogonality of the `d^2` displacement operators. -/
theorem trace_disp_orth {ω : ℂ} (hω : IsPrimitiveRoot ω d) (p q : ZMod d × ZMod d) :
    Matrix.trace ((disp ω p)ᴴ * disp ω q) = if p = q then (d : ℂ) else 0 := by
  rw [Matrix.trace]
  have hdiag : ∀ j : ZMod d,
      Matrix.diag ((disp ω p)ᴴ * disp ω q) j =
        if p.2 = q.2 then ω ^ ((q.1 - p.1) * j).val else 0 := by
    intro j
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, disp_apply]
    rw [Finset.sum_eq_single (j + q.2)]
    · by_cases hz : p.2 = q.2
      · simp only [hz, ↓reduceIte, star_pow_val_mul_pow_val hω]
      · have hne : j + q.2 ≠ j + p.2 := fun hh => hz (add_left_cancel hh).symm
        simp only [hne, hz, ↓reduceIte, star_zero, zero_mul]
    · intro i _ hne
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hdiag]
  by_cases hz : p.2 = q.2
  · simp only [hz, ↓reduceIte]
    rw [sum_root_zmod hω]
    by_cases hx : p.1 = q.1
    · have hpq : p = q := Prod.ext hx hz
      simp only [hpq, sub_self, ↓reduceIte]
    · have hpq : p ≠ q := fun hp => hx (congrArg Prod.fst hp)
      have hsub : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      simp only [hsub, hpq, ↓reduceIte]
  · have hpq : p ≠ q := fun hp => hz (congrArg Prod.snd hp)
    simp only [hpq, hz, ↓reduceIte, Finset.sum_const_zero]

/-- The `d^2` displacement operators `disp ω` are linearly independent over `ℂ`. -/
theorem disp_linearIndependent {ω : ℂ} (hω : IsPrimitiveRoot ω d) :
    LinearIndependent ℂ (disp (d := d) ω) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have hmul : Matrix.trace ((disp (d := d) ω q)ᴴ * ∑ p : ZMod d × ZMod d, c p • disp (d := d) ω p) = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum] at hmul
  have hterm : ∀ p : ZMod d × ZMod d,
      Matrix.trace ((disp (d := d) ω q)ᴴ * (c p • disp (d := d) ω p)) =
        if q = p then c q * (d : ℂ) else 0 := by
    intro p
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_disp_orth hω]
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte]
    · simp only [hqp, ↓reduceIte, mul_zero]
  simp_rw [hterm] at hmul
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hmul
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  exact (mul_eq_zero.mp hmul).resolve_right hd

end Representation

end InfoGeometry.Algebraic.FiniteHeisenbergRepresentation
