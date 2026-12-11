/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Dual-Potential Zorn Wave Calculus and Two-Sheet Current Compatibility

Implements the noncommutative `NCZorn R` four-potential wave calculus over an
arbitrary `[Ring R]` with commuting additive spacetime derivations `(∂_t, ∂_1, ∂_2, ∂_3)`
and proves:

1. **Operator wave factorizations & Cabibbo–Ferrari gauge invariance:**
   `zornD (zornDBar F) = zornBox F`, `zornDBar (zornD F) = zornBox F`,
   invariant off-diagonal `(E, B)` under additive gauge shifts `(Λ_e, Λ_m)`,
   and diagonal gauge shift `F_b ↦ F_b - □ Λ_m`.
2. **Source compatibility & axial wave defect (`□ F.b = Γ + Γ`):**
   - `source_diagonal_defect`
   - `dual_source_conservation`
   - `sheetSource_exchange`
   - `axial_diagonal_wave_eq_exchange`
   - `exchange_eq_zero_of_axial_diagonal_zero` (assuming `[Module ℝ R]`)
   - `nonzero_exchange_incompatible` (assuming `[Module ℝ R]`)
3. **Dynamical link-current compensation (`∂_μ J_link^μ = -(g • (Γ + Γ))`) and
   auxiliary scalar extension (`F.b = χ ⇒ □ χ = Γ + Γ`).**
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.DualPotentialCurrentCompatibility

/-! ## 1. Ordered noncommutative Zorn carrier and spacetime derivation frame -/

/-- Noncommutative Zorn matrix `[[a, x], [y, b]]_Z` over an arbitrary ring `R`. -/
@[ext]
structure NCZorn (R : Type*) where
  a : R
  x : Fin 3 → R
  y : Fin 3 → R
  b : R

@[simp] theorem NCZorn.mk_a {R : Type*} (a : R) (x y : Fin 3 → R) (b : R) :
    (⟨a, x, y, b⟩ : NCZorn R).a = a := rfl
@[simp] theorem NCZorn.mk_x {R : Type*} (a : R) (x y : Fin 3 → R) (b : R) :
    (⟨a, x, y, b⟩ : NCZorn R).x = x := rfl
@[simp] theorem NCZorn.mk_y {R : Type*} (a : R) (x y : Fin 3 → R) (b : R) :
    (⟨a, x, y, b⟩ : NCZorn R).y = y := rfl
@[simp] theorem NCZorn.mk_b {R : Type*} (a : R) (x y : Fin 3 → R) (b : R) :
    (⟨a, x, y, b⟩ : NCZorn R).b = b := rfl

def zeroNCZorn (R : Type*) [Zero R] : NCZorn R :=
  ⟨0, fun _ => 0, fun _ => 0, 0⟩

instance {R : Type*} [Inhabited R] : Inhabited (NCZorn R) :=
  ⟨⟨default, fun _ => default, fun _ => default, default⟩⟩

/-- Commuting additive spacetime derivatives `(∂_t, ∂_1, ∂_2, ∂_3)` on `[Ring R]`. -/
def ZornWaveDerivs (R : Type*) [Ring R] : Type _ :=
  { d : (R → R) × (Fin 3 → R → R) //
    (∀ u v, d.1 (u + v) = d.1 u + d.1 v) ∧
    (∀ u, d.1 (-u) = -d.1 u) ∧
    (∀ i u v, d.2 i (u + v) = d.2 i u + d.2 i v) ∧
    (∀ i u, d.2 i (-u) = -d.2 i u) ∧
    (∀ i u, d.1 (d.2 i u) = d.2 i (d.1 u)) ∧
    (∀ i j u, d.2 i (d.2 j u) = d.2 j (d.2 i u)) }

def ZornWaveDerivs.dt {R : Type*} [Ring R] (D : ZornWaveDerivs R) : R → R := D.1.1
def ZornWaveDerivs.ds {R : Type*} [Ring R] (D : ZornWaveDerivs R) : Fin 3 → R → R := D.1.2
theorem ZornWaveDerivs.dt_add {R : Type*} [Ring R] (D : ZornWaveDerivs R) (u v : R) :
    D.dt (u + v) = D.dt u + D.dt v := D.2.1 u v
theorem ZornWaveDerivs.dt_neg {R : Type*} [Ring R] (D : ZornWaveDerivs R) (u : R) :
    D.dt (-u) = -D.dt u := D.2.2.1 u
theorem ZornWaveDerivs.ds_add {R : Type*} [Ring R] (D : ZornWaveDerivs R) (i : Fin 3) (u v : R) :
    D.ds i (u + v) = D.ds i u + D.ds i v := D.2.2.2.1 i u v
theorem ZornWaveDerivs.ds_neg {R : Type*} [Ring R] (D : ZornWaveDerivs R) (i : Fin 3) (u : R) :
    D.ds i (-u) = -D.ds i u := D.2.2.2.2.1 i u
theorem ZornWaveDerivs.comm_ts {R : Type*} [Ring R] (D : ZornWaveDerivs R) (i : Fin 3) (u : R) :
    D.dt (D.ds i u) = D.ds i (D.dt u) := D.2.2.2.2.2.1 i u
theorem ZornWaveDerivs.comm_ss {R : Type*} [Ring R] (D : ZornWaveDerivs R) (i j : Fin 3) (u : R) :
    D.ds i (D.ds j u) = D.ds j (D.ds i u) := D.2.2.2.2.2.2 i j u

/-- Constructive zero-derivation instance witnessing non-degeneracy of `ZornWaveDerivs`. -/
def zeroWaveDerivs (R : Type*) [Ring R] : ZornWaveDerivs R :=
  ⟨⟨fun _ => 0, fun _ _ => 0⟩,
    fun _ _ => (add_zero 0).symm,
    fun _ => neg_zero.symm,
    fun _ _ _ => (add_zero 0).symm,
    fun _ _ => neg_zero.symm,
    fun _ _ => rfl,
    fun _ _ _ => rfl⟩

instance {R : Type*} [Ring R] : Inhabited (ZornWaveDerivs R) :=
  ⟨zeroWaveDerivs R⟩

section WaveCalculus

variable {R : Type*} [Ring R] (D : ZornWaveDerivs R)

private lemma dt_sub (u v : R) : D.dt (u - v) = D.dt u - D.dt v := by
  rw [sub_eq_add_neg, D.dt_add, D.dt_neg, ← sub_eq_add_neg]

private lemma ds_sub (i : Fin 3) (u v : R) : D.ds i (u - v) = D.ds i u - D.ds i v := by
  rw [sub_eq_add_neg, D.ds_add, D.ds_neg, ← sub_eq_add_neg]

private lemma dt_zero : D.dt 0 = 0 := by
  have h := D.dt_add 0 0
  rw [add_zero] at h
  have hsub := congrArg (fun z : R => z - D.dt 0) h
  rw [add_sub_cancel_right, sub_self] at hsub
  exact hsub.symm

private lemma ds_zero (i : Fin 3) : D.ds i 0 = 0 := by
  have h := D.ds_add i 0 0
  rw [add_zero] at h
  have hsub := congrArg (fun z : R => z - D.ds i 0) h
  rw [add_sub_cancel_right, sub_self] at hsub
  exact hsub.symm

def grad (f : R) : Fin 3 → R :=
  fun i => D.ds i f

def div (v : Fin 3 → R) : R :=
  D.ds 0 (v 0) + D.ds 1 (v 1) + D.ds 2 (v 2)

def curl (v : Fin 3 → R) : Fin 3 → R
  | 0 => D.ds 1 (v 2) - D.ds 2 (v 1)
  | 1 => D.ds 2 (v 0) - D.ds 0 (v 2)
  | 2 => D.ds 0 (v 1) - D.ds 1 (v 0)

def lap (f : R) : R :=
  D.ds 0 (D.ds 0 f) + D.ds 1 (D.ds 1 f) + D.ds 2 (D.ds 2 f)

def box (f : R) : R :=
  D.dt (D.dt f) - lap D f

/-- Forward Zorn differential operator `D Z` sending potentials `[[φ_e, C], [A, φ_m]]_Z`
to `[[∂_t φ_e + div A, -B], [-E, ∂_t φ_m + div C]]_Z`. -/
def zornD (Z : NCZorn R) : NCZorn R :=
  ⟨D.dt Z.a + div D Z.y,
   fun i => D.dt (Z.x i) + grad D Z.b i - curl D Z.y i,
   fun i => D.dt (Z.y i) + grad D Z.a i + curl D Z.x i,
   D.dt Z.b + div D Z.x⟩

/-- Conjugate Zorn differential operator `D̄ F`. -/
def zornDBar (F : NCZorn R) : NCZorn R :=
  ⟨D.dt F.a - div D F.y,
   fun i => D.dt (F.x i) - grad D F.b i + curl D F.y i,
   fun i => D.dt (F.y i) - grad D F.a i - curl D F.x i,
   D.dt F.b - div D F.x⟩

def zornBox (F : NCZorn R) : NCZorn R :=
  ⟨box D F.a, fun i => box D (F.x i), fun i => box D (F.y i), box D F.b⟩

/-- Electric field `E = -∇φ_e - ∂_t A - ∇×C` in Cabibbo–Ferrari convention. -/
def elecField (φ_e : R) (A C : Fin 3 → R) : Fin 3 → R :=
  fun i => -grad D φ_e i - D.dt (A i) - curl D C i

/-- Magnetic field `B = -∇φ_m - ∂_t C + ∇×A` in Cabibbo–Ferrari convention. -/
def magField (φ_m : R) (C A : Fin 3 → R) : Fin 3 → R :=
  fun i => -grad D φ_m i - D.dt (C i) + curl D A i

/-- Packaging of two four-potentials `(φ_e, A)` and `(φ_m, C)` into `NCZorn R`. -/
def potentialZorn (φ_e : R) (C A : Fin 3 → R) (φ_m : R) : NCZorn R :=
  ⟨φ_e, C, A, φ_m⟩

theorem zornD_potentialZorn_eq (φ_e : R) (C A : Fin 3 → R) (φ_m : R) :
    let F := zornD D (potentialZorn φ_e C A φ_m)
    F.a = D.dt φ_e + div D A ∧
    F.b = D.dt φ_m + div D C ∧
    (∀ i, F.x i = -magField D φ_m C A i) ∧
    (∀ i, F.y i = -elecField D φ_e A C i) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro i <;>
    simp [zornD, potentialZorn, magField, elecField] <;> abel

private lemma div_grad_eq_lap (f : R) : div D (grad D f) = lap D f := rfl

private lemma curl_grad_zero (f : R) (i : Fin 3) : curl D (grad D f) i = 0 := by
  fin_cases i <;> simp [curl, grad, D.comm_ss]

private lemma div_curl_zero (v : Fin 3 → R) : div D (curl D v) = 0 := by
  simp only [div, curl, ds_sub]
  rw [D.comm_ss 0 1 (v 2), D.comm_ss 0 2 (v 1), D.comm_ss 1 2 (v 0),
    D.comm_ss 1 0 (v 2), D.comm_ss 2 0 (v 1), D.comm_ss 2 1 (v 0)]
  abel

private lemma dt_div (v : Fin 3 → R) : D.dt (div D v) = div D (fun i => D.dt (v i)) := by
  simp [div, D.dt_add, D.comm_ts]

private lemma dt_curl (v : Fin 3 → R) (i : Fin 3) :
    D.dt (curl D v i) = curl D (fun j => D.dt (v j)) i := by
  fin_cases i <;> simp [curl, dt_sub, D.comm_ts]

private lemma vec_bac_cab_curl_curl (v : Fin 3 → R) (i : Fin 3) :
    grad D (div D v) i - curl D (curl D v) i = lap D (v i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · simp only [grad, div, curl, lap, D.ds_add, ds_sub]
    rw [D.comm_ss 1 0 (v 1), D.comm_ss 2 0 (v 2)]
    abel
  · simp only [grad, div, curl, lap, D.ds_add, ds_sub]
    rw [D.comm_ss 1 0 (v 0), D.comm_ss 2 1 (v 2)]
    abel
  · simp only [grad, div, curl, lap, D.ds_add, ds_sub]
    rw [D.comm_ss 2 0 (v 0), D.comm_ss 2 1 (v 1)]
    abel

/-- **First Wave Factorization (`D D̄ = □`):** over any possibly noncommutative ring `R`. -/
theorem zornD_zornDBar (F : NCZorn R) :
    zornD D (zornDBar D F) = zornBox D F := by
  apply NCZorn.ext
  · dsimp [zornD, zornDBar, zornBox, box]
    rw [dt_sub, dt_div]
    have hdiv_sub :
        div D (fun i => D.dt (F.y i) - grad D F.a i - curl D F.x i) =
          div D (fun i => D.dt (F.y i)) - lap D F.a - div D (curl D F.x) := by
      simp only [div, ds_sub, grad, lap]
      abel
    rw [hdiv_sub, div_curl_zero, sub_zero]
    abel
  · funext i
    dsimp [zornD, zornDBar, zornBox, box]
    have h1 : D.dt (D.dt (F.x i) - grad D F.b i + curl D F.y i) =
        D.dt (D.dt (F.x i)) - D.dt (grad D F.b i) + D.dt (curl D F.y i) := by
      rw [D.dt_add, dt_sub]
    have h2 : grad D (D.dt F.b - div D F.x) i =
        D.ds i (D.dt F.b) - grad D (div D F.x) i := by
      simp [grad, ds_sub]
    have h3 : curl D (fun j => D.dt (F.y j) - grad D F.a j - curl D F.x j) i =
        D.dt (curl D F.y i) - curl D (grad D F.a) i - curl D (curl D F.x) i := by
      have hsub1 : ∀ u v w : Fin 3 → R,
          curl D (fun j => u j - v j - w j) i = curl D u i - curl D v i - curl D w i := by
        intro u v w
        fin_cases i <;> simp only [curl, ds_sub] <;> abel
      rw [hsub1, dt_curl]
    rw [h1, h2, h3, curl_grad_zero]
    have hcomm : D.dt (grad D F.b i) = D.ds i (D.dt F.b) := D.comm_ts i F.b
    have hlapse := vec_bac_cab_curl_curl D F.x i
    rw [hcomm]
    calc
      D.dt (D.dt (F.x i)) - D.ds i (D.dt F.b) + D.dt (curl D F.y i) +
          (D.ds i (D.dt F.b) - grad D (div D F.x) i) -
          (D.dt (curl D F.y i) - 0 - curl D (curl D F.x) i)
          = D.dt (D.dt (F.x i)) - (grad D (div D F.x) i - curl D (curl D F.x) i) := by abel
      _ = D.dt (D.dt (F.x i)) - lap D (F.x i) := by rw [hlapse]
  · funext i
    dsimp [zornD, zornDBar, zornBox, box]
    have h1 : D.dt (D.dt (F.y i) - grad D F.a i - curl D F.x i) =
        D.dt (D.dt (F.y i)) - D.dt (grad D F.a i) - D.dt (curl D F.x i) := by
      rw [dt_sub, dt_sub]
    have h2 : grad D (D.dt F.a - div D F.y) i =
        D.ds i (D.dt F.a) - grad D (div D F.y) i := by
      simp [grad, ds_sub]
    have h3 : curl D (fun j => D.dt (F.x j) - grad D F.b j + curl D F.y j) i =
        D.dt (curl D F.x i) - curl D (grad D F.b) i + curl D (curl D F.y) i := by
      have hadd1 : ∀ u v w : Fin 3 → R,
          curl D (fun j => u j - v j + w j) i = curl D u i - curl D v i + curl D w i := by
        intro u v w
        fin_cases i <;> simp only [curl, ds_sub, D.ds_add] <;> abel
      rw [hadd1, dt_curl]
    rw [h1, h2, h3, curl_grad_zero]
    have hcomm : D.dt (grad D F.a i) = D.ds i (D.dt F.a) := D.comm_ts i F.a
    have hlapse := vec_bac_cab_curl_curl D F.y i
    rw [hcomm]
    calc
      D.dt (D.dt (F.y i)) - D.ds i (D.dt F.a) - D.dt (curl D F.x i) +
          (D.ds i (D.dt F.a) - grad D (div D F.y) i) +
          (D.dt (curl D F.x i) - 0 + curl D (curl D F.y) i)
          = D.dt (D.dt (F.y i)) - (grad D (div D F.y) i - curl D (curl D F.y) i) := by abel
      _ = D.dt (D.dt (F.y i)) - lap D (F.y i) := by rw [hlapse]
  · dsimp [zornD, zornDBar, zornBox, box]
    rw [dt_sub, dt_div]
    have hdiv_add :
        div D (fun i => D.dt (F.x i) - grad D F.b i + curl D F.y i) =
          div D (fun i => D.dt (F.x i)) - lap D F.b + div D (curl D F.y) := by
      simp only [div, D.ds_add, ds_sub, grad, lap]
      abel
    rw [hdiv_add, div_curl_zero, add_zero]
    abel

/-- **Second Wave Factorization (`D̄ D = □`).** -/
theorem zornDBar_zornD (Z : NCZorn R) :
    zornDBar D (zornD D Z) = zornBox D Z := by
  apply NCZorn.ext
  · dsimp [zornDBar, zornD, zornBox, box]
    rw [D.dt_add, dt_div]
    have hdiv_add :
        div D (fun i => D.dt (Z.y i) + grad D Z.a i + curl D Z.x i) =
          div D (fun i => D.dt (Z.y i)) + lap D Z.a + div D (curl D Z.x) := by
      simp only [div, D.ds_add, grad, lap]
      abel
    rw [hdiv_add, div_curl_zero, add_zero]
    abel
  · funext i
    dsimp [zornDBar, zornD, zornBox, box]
    have h1 : D.dt (D.dt (Z.x i) + grad D Z.b i - curl D Z.y i) =
        D.dt (D.dt (Z.x i)) + D.dt (grad D Z.b i) - D.dt (curl D Z.y i) := by
      rw [dt_sub, D.dt_add]
    have h2 : grad D (D.dt Z.b + div D Z.x) i =
        D.ds i (D.dt Z.b) + grad D (div D Z.x) i := by
      simp [grad, D.ds_add]
    have h3 : curl D (fun j => D.dt (Z.y j) + grad D Z.a j + curl D Z.x j) i =
        D.dt (curl D Z.y i) + curl D (grad D Z.a) i + curl D (curl D Z.x) i := by
      have hadd1 : ∀ u v w : Fin 3 → R,
          curl D (fun j => u j + v j + w j) i = curl D u i + curl D v i + curl D w i := by
        intro u v w
        fin_cases i <;> simp only [curl, D.ds_add] <;> abel
      rw [hadd1, dt_curl]
    rw [h1, h2, h3, curl_grad_zero]
    dsimp [grad]
    rw [D.comm_ts i Z.b]
    have hlapse := vec_bac_cab_curl_curl D Z.x i
    calc
      D.dt (D.dt (Z.x i)) + D.ds i (D.dt Z.b) - D.dt (curl D Z.y i) -
          (D.ds i (D.dt Z.b) + grad D (div D Z.x) i) +
          (D.dt (curl D Z.y i) + 0 + curl D (curl D Z.x) i)
          = D.dt (D.dt (Z.x i)) - (grad D (div D Z.x) i - curl D (curl D Z.x) i) := by abel
      _ = D.dt (D.dt (Z.x i)) - lap D (Z.x i) := by rw [hlapse]
  · funext i
    dsimp [zornDBar, zornD, zornBox, box]
    have h1 : D.dt (D.dt (Z.y i) + grad D Z.a i + curl D Z.x i) =
        D.dt (D.dt (Z.y i)) + D.dt (grad D Z.a i) + D.dt (curl D Z.x i) := by
      rw [D.dt_add, D.dt_add]
    have h2 : grad D (D.dt Z.a + div D Z.y) i =
        D.ds i (D.dt Z.a) + grad D (div D Z.y) i := by
      simp [grad, D.ds_add]
    have h3 : curl D (fun j => D.dt (Z.x j) + grad D Z.b j - curl D Z.y j) i =
        D.dt (curl D Z.x i) + curl D (grad D Z.b) i - curl D (curl D Z.y) i := by
      have haddsub : ∀ u v w : Fin 3 → R,
          curl D (fun j => u j + v j - w j) i = curl D u i + curl D v i - curl D w i := by
        intro u v w
        fin_cases i <;> simp only [curl, D.ds_add, ds_sub] <;> abel
      rw [haddsub, dt_curl]
    rw [h1, h2, h3, curl_grad_zero]
    dsimp [grad]
    rw [D.comm_ts i Z.a]
    have hlapse := vec_bac_cab_curl_curl D Z.y i
    calc
      D.dt (D.dt (Z.y i)) + D.ds i (D.dt Z.a) + D.dt (curl D Z.x i) -
          (D.ds i (D.dt Z.a) + grad D (div D Z.y) i) -
          (D.dt (curl D Z.x i) + 0 - curl D (curl D Z.y) i)
          = D.dt (D.dt (Z.y i)) - (grad D (div D Z.y) i - curl D (curl D Z.y) i) := by abel
      _ = D.dt (D.dt (Z.y i)) - lap D (Z.y i) := by rw [hlapse]
  · dsimp [zornDBar, zornD, zornBox, box]
    rw [D.dt_add, dt_div]
    have hdiv_sub :
        div D (fun i => D.dt (Z.x i) + grad D Z.b i - curl D Z.y i) =
          div D (fun i => D.dt (Z.x i)) + lap D Z.b - div D (curl D Z.y) := by
      simp only [div, D.ds_add, ds_sub, grad, lap]
      abel
    rw [hdiv_sub, div_curl_zero, sub_zero]
    abel

/-- **Cabibbo–Ferrari Gauge Invariance and Diagonal Shift:**
shifting `(φ_e, A) ↦ (φ_e - ∂_t Λ_e, A + ∇Λ_e)` and
`(φ_m, C) ↦ (φ_m - ∂_t Λ_m, C + ∇Λ_m)` preserves both `E` and `B`, while shifting
the two Lorenz diagonals `(F_a, F_b) ↦ (F_a - □ Λ_e, F_b - □ Λ_m)`. -/
theorem cabibbo_ferrari_gauge_shift (φ_e φ_m Λ_e Λ_m : R) (C A : Fin 3 → R) :
    let φ_e' := φ_e - D.dt Λ_e
    let A' := fun i => A i + grad D Λ_e i
    let φ_m' := φ_m - D.dt Λ_m
    let C' := fun i => C i + grad D Λ_m i
    elecField D φ_e' A' C' = elecField D φ_e A C ∧
    magField D φ_m' C' A' = magField D φ_m C A ∧
    (zornD D (potentialZorn φ_e' C' A' φ_m')).a =
      (zornD D (potentialZorn φ_e C A φ_m)).a - box D Λ_e ∧
    (zornD D (potentialZorn φ_e' C' A' φ_m')).b =
      (zornD D (potentialZorn φ_e C A φ_m)).b - box D Λ_m := by
  intro φ_e' A' φ_m' C'
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    dsimp [elecField, φ_e', A', C', grad]
    have hcurl : curl D (fun j => C j + D.ds j Λ_m) i = curl D C i + curl D (grad D Λ_m) i := by
      fin_cases i <;> simp only [curl, grad, D.ds_add] <;> abel
    rw [ds_sub, D.dt_add, hcurl, curl_grad_zero, D.comm_ts]
    abel
  · ext i
    dsimp [magField, φ_m', C', A', grad]
    have hcurl : curl D (fun j => A j + D.ds j Λ_e) i = curl D A i + curl D (grad D Λ_e) i := by
      fin_cases i <;> simp only [curl, grad, D.ds_add] <;> abel
    rw [ds_sub, D.dt_add, hcurl, curl_grad_zero, D.comm_ts]
    abel
  · dsimp [zornD, potentialZorn, φ_e', A', div, grad, box, lap]
    rw [dt_sub, D.ds_add, D.ds_add, D.ds_add]
    abel
  · dsimp [zornD, potentialZorn, φ_m', C', div, grad, box, lap]
    rw [dt_sub, D.ds_add, D.ds_add, D.ds_add]
    abel

/-- Explicit expansion of `zornDBar F = J` for zero-diagonal fields `F = [[0, -B], [-E, 0]]_Z`
into the four dual Maxwell equations. -/
theorem dual_maxwell_expansion (E B : Fin 3 → R) (J : NCZorn R)
    (hmax : zornDBar D ⟨0, fun i => -B i, fun i => -E i, 0⟩ = J) :
    div D E = J.a ∧
    (∀ i, curl D B i - D.dt (E i) = J.y i) ∧
    div D B = J.b ∧
    (∀ i, -curl D E i - D.dt (B i) = J.x i) := by
  have ha := congrArg NCZorn.a hmax
  have hy := fun i => congrArg (fun Z : NCZorn R => Z.y i) hmax
  have hb := congrArg NCZorn.b hmax
  have hx := fun i => congrArg (fun Z : NCZorn R => Z.x i) hmax
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ha]
    dsimp [zornDBar, div]
    rw [dt_zero, D.ds_neg, D.ds_neg, D.ds_neg]
    abel
  · intro i
    have hi := (hy i).symm
    have hc : curl D (fun j => -B j) i = -curl D B i := by
      fin_cases i <;> simp only [curl, D.ds_neg] <;> abel
    rw [hi]
    dsimp [zornDBar, grad]
    rw [D.dt_neg, ds_zero, hc]
    abel
  · rw [← hb]
    dsimp [zornDBar, div]
    rw [dt_zero, D.ds_neg, D.ds_neg, D.ds_neg]
    abel
  · intro i
    have hi := (hx i).symm
    have hc : curl D (fun j => -E j) i = -curl D E i := by
      fin_cases i <;> simp only [curl, D.ds_neg] <;> abel
    rw [hi]
    dsimp [zornDBar, grad]
    rw [D.dt_neg, ds_zero, hc]
    abel

/-! ## 2. Source compatibility, sheet exchange `□ F.b = Γ + Γ`, and link compensation -/

/-- **Source Diagonal Defect (`zornDBar F = J`):**
over an arbitrary ring `R`, the two Zorn source divergences equal `□ F.a` and `□ F.b`. -/
theorem source_diagonal_defect (F J : NCZorn R) (hsource : zornDBar D F = J) :
    D.dt J.a + div D J.y = box D F.a ∧ D.dt J.b + div D J.x = box D F.b := by
  have h := zornD_zornDBar D F
  rw [hsource] at h
  exact ⟨congrArg NCZorn.a h, congrArg NCZorn.b h⟩

/-- **Dual Source Conservation:** any zero-diagonal field (`F.a = 0 ∧ F.b = 0`)
forces both four-currents `(J.a, J.y)` and `(J.b, J.x)` to be identically conserved. -/
theorem dual_source_conservation (F J : NCZorn R)
    (hsource : zornDBar D F = J) (hdiag : F.a = 0 ∧ F.b = 0) :
    D.dt J.a + div D J.y = 0 ∧ D.dt J.b + div D J.x = 0 := by
  have hdef := source_diagonal_defect D F J hsource
  have hbox0 : box D 0 = 0 := by
    simp [box, lap, dt_zero, ds_zero]
  rw [hdiag.1, hdiag.2, hbox0] at hdef
  exact hdef

/-- Package two matter-sheet four-currents `J_+ = (ρ_+, j_+)` and `J_- = (ρ_-, j_-)`
into the sum-difference `NCZorn R` source `⟨ρ_+ + ρ_-, j_+ - j_-, j_+ + j_-, ρ_+ - ρ_-⟩`. -/
def sheetSource (Jp Jm : R × (Fin 3 → R)) : NCZorn R :=
  ⟨Jp.1 + Jm.1, fun i => Jp.2 i - Jm.2 i, fun i => Jp.2 i + Jm.2 i, Jp.1 - Jm.1⟩

/-- **Sheet-Source Exchange Law:** opposite-sign sheet continuities
`∂_μ J_+^μ = Γ` and `∂_μ J_-^μ = -Γ` yield `∂_μ J_V^μ = 0` and `∂_μ J_A^μ = Γ + Γ`. -/
theorem sheetSource_exchange (Jp Jm : R × (Fin 3 → R)) (Γ : R)
    (hp : D.dt Jp.1 + div D Jp.2 = Γ)
    (hm : D.dt Jm.1 + div D Jm.2 = -Γ) :
    D.dt (sheetSource Jp Jm).a + div D (sheetSource Jp Jm).y = 0 ∧
    D.dt (sheetSource Jp Jm).b + div D (sheetSource Jp Jm).x = Γ + Γ := by
  dsimp [div] at hp hm
  dsimp [sheetSource, div]
  constructor
  · rw [D.dt_add, D.ds_add, D.ds_add, D.ds_add]
    calc
      (D.dt Jp.1 + D.dt Jm.1) +
          ((D.ds 0 (Jp.2 0) + D.ds 0 (Jm.2 0)) +
            (D.ds 1 (Jp.2 1) + D.ds 1 (Jm.2 1)) +
            (D.ds 2 (Jp.2 2) + D.ds 2 (Jm.2 2)))
          = (D.dt Jp.1 + (D.ds 0 (Jp.2 0) + D.ds 1 (Jp.2 1) + D.ds 2 (Jp.2 2))) +
            (D.dt Jm.1 + (D.ds 0 (Jm.2 0) + D.ds 1 (Jm.2 1) + D.ds 2 (Jm.2 2))) := by abel
      _ = Γ + -Γ := by rw [hp, hm]
      _ = 0 := add_neg_cancel Γ
  · rw [dt_sub, ds_sub, ds_sub, ds_sub]
    calc
      (D.dt Jp.1 - D.dt Jm.1) +
          ((D.ds 0 (Jp.2 0) - D.ds 0 (Jm.2 0)) +
            (D.ds 1 (Jp.2 1) - D.ds 1 (Jm.2 1)) +
            (D.ds 2 (Jp.2 2) - D.ds 2 (Jm.2 2)))
          = (D.dt Jp.1 + (D.ds 0 (Jp.2 0) + D.ds 1 (Jp.2 1) + D.ds 2 (Jp.2 2))) -
            (D.dt Jm.1 + (D.ds 0 (Jm.2 0) + D.ds 1 (Jm.2 1) + D.ds 2 (Jm.2 2))) := by abel
      _ = Γ - -Γ := by rw [hp, hm]
      _ = Γ + Γ := sub_neg_eq_add Γ Γ

/-- **Decisive Compatibility Condition (`□ F.b = Γ + Γ`):**
identifying the dual-Maxwell source with `sheetSource Jp Jm` enforces
`□ F.a = 0` and `□ F.b = Γ + Γ`. -/
theorem axial_diagonal_wave_eq_exchange
    (F : NCZorn R) (Jp Jm : R × (Fin 3 → R)) (Γ : R)
    (hsource : zornDBar D F = sheetSource Jp Jm)
    (hp : D.dt Jp.1 + div D Jp.2 = Γ)
    (hm : D.dt Jm.1 + div D Jm.2 = -Γ) :
    box D F.a = 0 ∧ box D F.b = Γ + Γ := by
  have hdef := source_diagonal_defect D F (sheetSource Jp Jm) hsource
  have hex := sheetSource_exchange D Jp Jm Γ hp hm
  rw [hex.1, hex.2] at hdef
  exact ⟨hdef.1.symm, hdef.2.symm⟩

/-- Over a characteristic-zero `[Module ℝ R]` carrier (supplying `1/2`),
vanishing `□ F.b = 0` forces `Γ = 0`. -/
theorem exchange_eq_zero_of_axial_diagonal_zero [Module ℝ R]
    (F : NCZorn R) (Jp Jm : R × (Fin 3 → R)) (Γ : R)
    (hsource : zornDBar D F = sheetSource Jp Jm)
    (hp : D.dt Jp.1 + div D Jp.2 = Γ)
    (hm : D.dt Jm.1 + div D Jm.2 = -Γ)
    (hb : box D F.b = 0) :
    Γ = 0 := by
  have hax := (axial_diagonal_wave_eq_exchange D F Jp Jm Γ hsource hp hm).2
  rw [hb] at hax
  have hsmul : Γ + Γ = (2 : ℝ) • Γ := by rw [two_smul]
  have hhalf := congrArg (fun u : R => (1 / 2 : ℝ) • u) hax.symm
  rw [hsmul, smul_smul, smul_zero] at hhalf
  have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [h1, one_smul] at hhalf
  exact hhalf

/-- Nonzero inter-sheet transfer `Γ ≠ 0` is incompatible with an ordinary
zero-diagonal dual-Maxwell field `(F.a = 0 ∧ F.b = 0)`. -/
theorem nonzero_exchange_incompatible [Module ℝ R]
    (F : NCZorn R) (Jp Jm : R × (Fin 3 → R)) (Γ : R)
    (hsource : zornDBar D F = sheetSource Jp Jm)
    (hp : D.dt Jp.1 + div D Jp.2 = Γ)
    (hm : D.dt Jm.1 + div D Jm.2 = -Γ)
    (hΓ : Γ ≠ 0) :
    ¬ (F.a = 0 ∧ F.b = 0) := by
  intro hdiag
  have hbox0 : box D F.b = 0 := by
    rw [hdiag.2]
    simp [box, lap, dt_zero, ds_zero]
  exact hΓ (exchange_eq_zero_of_axial_diagonal_zero D F Jp Jm Γ hsource hp hm hbox0)

/-- **Section 5A: Link-Current Compensation Theorem:**
multiplying the sheet-difference current by magnetic charge `g` (`g • (J_+ - J_-)`)
and adding a dynamical link current `J_link` with `∂_μ J_link^μ = -((2 * g) • Γ)` makes
the total magnetic source identically conserved. -/
theorem link_compensated_magnetic_current_conserved [Module ℝ R]
    (Jp Jm Jlink : R × (Fin 3 → R)) (g : ℝ) (Γ : R)
    (hp : D.dt Jp.1 + div D Jp.2 = Γ)
    (hm : D.dt Jm.1 + div D Jm.2 = -Γ)
    (hdt_smul : ∀ (c : ℝ) (u : R), D.dt (c • u) = c • D.dt u)
    (hds_smul : ∀ (i : Fin 3) (c : ℝ) (u : R), D.ds i (c • u) = c • D.ds i u)
    (hlink : D.dt Jlink.1 + div D Jlink.2 = -((2 * g) • Γ)) :
    let Jm_tot_rho := g • (Jp.1 - Jm.1) + Jlink.1
    let Jm_tot_j : Fin 3 → R := fun i => g • (Jp.2 i - Jm.2 i) + Jlink.2 i
    D.dt Jm_tot_rho + div D Jm_tot_j = 0 := by
  have hex := (sheetSource_exchange D Jp Jm Γ hp hm).2
  dsimp [div] at hlink
  dsimp [sheetSource, div] at hex ⊢
  rw [D.dt_add, hdt_smul, D.ds_add, D.ds_add, D.ds_add, hds_smul, hds_smul, hds_smul]
  have hgroup :
      g • D.dt (Jp.1 - Jm.1) + D.dt Jlink.1 +
          (g • D.ds 0 (Jp.2 0 - Jm.2 0) + D.ds 0 (Jlink.2 0) +
            (g • D.ds 1 (Jp.2 1 - Jm.2 1) + D.ds 1 (Jlink.2 1)) +
            (g • D.ds 2 (Jp.2 2 - Jm.2 2) + D.ds 2 (Jlink.2 2))) =
        g • (D.dt (Jp.1 - Jm.1) +
            (D.ds 0 (Jp.2 0 - Jm.2 0) + D.ds 1 (Jp.2 1 - Jm.2 1) + D.ds 2 (Jp.2 2 - Jm.2 2))) +
          (D.dt Jlink.1 + (D.ds 0 (Jlink.2 0) + D.ds 1 (Jlink.2 1) + D.ds 2 (Jlink.2 2))) := by
    rw [smul_add, smul_add, smul_add]
    abel
  rw [hgroup, hex, hlink, ← two_smul ℝ Γ, smul_smul, mul_comm g 2, add_neg_cancel]

/-- **Section 5B: Auxiliary Scalar Field Extension (`F_b = χ`):**
retaining `F.b = χ` and `F.a = 0` gives `□ χ = Γ + Γ` and explicit modified
magnetic Gauss & Faraday laws `(∇·B + ∂_t χ = ρ_m, -∇×E - ∂_t B - ∇χ = j_m)`. -/
theorem auxiliary_scalar_chi_extension
    (E B : Fin 3 → R) (χ : R) (Jp Jm : R × (Fin 3 → R)) (Γ : R)
    (hsource : zornDBar D ⟨0, fun i => -B i, fun i => -E i, χ⟩ = sheetSource Jp Jm)
    (hp : D.dt Jp.1 + div D Jp.2 = Γ)
    (hm : D.dt Jm.1 + div D Jm.2 = -Γ) :
    box D χ = Γ + Γ ∧
    div D B + D.dt χ = Jp.1 - Jm.1 ∧
    (∀ i, -curl D E i - D.dt (B i) - grad D χ i = Jp.2 i - Jm.2 i) := by
  have hax := (axial_diagonal_wave_eq_exchange D ⟨0, fun i => -B i, fun i => -E i, χ⟩
    Jp Jm Γ hsource hp hm).2
  have hb := congrArg NCZorn.b hsource
  have hx := fun i => congrArg (fun Z : NCZorn R => Z.x i) hsource
  refine ⟨hax, ?_, ?_⟩
  · dsimp [zornDBar, sheetSource, div] at hb
    rw [D.ds_neg, D.ds_neg, D.ds_neg] at hb
    dsimp [div]
    rw [← hb]
    abel
  · intro i
    have hxi := hx i
    have hc : curl D (fun j => -E j) i = -curl D E i := by
      fin_cases i <;> simp only [curl, D.ds_neg] <;> abel
    dsimp [zornDBar, sheetSource] at hxi
    rw [D.dt_neg, hc] at hxi
    rw [← hxi]
    abel

end WaveCalculus

end InfoGeometry.Canonical.DualPotentialCurrentCompatibility
