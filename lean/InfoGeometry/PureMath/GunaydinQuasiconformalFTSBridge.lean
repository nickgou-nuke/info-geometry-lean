/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace InfoGeometry.PureMath.GunaydinQuasiconformalFTSBridge

open scoped Matrix

@[ext]
structure Sym3R where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

instance : Inhabited Sym3R := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

def sym3Zero : Sym3R := ⟨0, 0, 0, 0, 0, 0⟩

def sym3One : Sym3R := ⟨1, 1, 1, 0, 0, 0⟩

def sym3ToMat (X : Sym3R) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![X.a, X.f, X.e;
     X.f, X.b, X.d;
     X.e, X.d, X.c]

def sym3Add (X Y : Sym3R) : Sym3R :=
  ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d, X.e + Y.e, X.f + Y.f⟩

def sym3Smul (r : ℝ) (X : Sym3R) : Sym3R :=
  ⟨r * X.a, r * X.b, r * X.c, r * X.d, r * X.e, r * X.f⟩

noncomputable def jMul (X Y : Sym3R) : Sym3R where
  a := X.a * Y.a + X.f * Y.f + X.e * Y.e
  b := X.f * Y.f + X.b * Y.b + X.d * Y.d
  c := X.e * Y.e + X.d * Y.d + X.c * Y.c
  d := (1 / 2 : ℝ) * ((X.f * Y.e + X.b * Y.d + X.d * Y.c) + (Y.f * X.e + Y.b * X.d + Y.d * X.c))
  e := (1 / 2 : ℝ) * ((X.a * Y.e + X.f * Y.d + X.e * Y.c) + (Y.a * X.e + Y.f * X.d + Y.e * X.c))
  f := (1 / 2 : ℝ) * ((X.a * Y.f + X.f * Y.b + X.e * Y.d) + (Y.a * X.f + Y.f * X.b + Y.e * X.d))

def sym3Norm3 (X : Sym3R) : ℝ :=
  X.a * X.b * X.c + 2 * X.d * X.e * X.f - X.a * X.d ^ 2 - X.b * X.e ^ 2 - X.c * X.f ^ 2

def jSharp (X : Sym3R) : Sym3R where
  a := X.b * X.c - X.d ^ 2
  b := X.a * X.c - X.e ^ 2
  c := X.a * X.b - X.f ^ 2
  d := X.e * X.f - X.a * X.d
  e := X.d * X.f - X.b * X.e
  f := X.d * X.e - X.c * X.f

theorem sym3_norm3_eq_det (X : Sym3R) :
    (sym3ToMat X).det = sym3Norm3 X := by
  rw [Matrix.det_fin_three]
  simp only [sym3ToMat, sym3Norm3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem j_mul_comm (X Y : Sym3R) : jMul X Y = jMul Y X := by
  ext <;> simp only [jMul] <;> ring

theorem j_mul_jordan_identity (X Y : Sym3R) :
    jMul (jMul (jMul X X) Y) X = jMul (jMul X X) (jMul Y X) := by
  ext <;> simp only [jMul] <;> ring

theorem j_mul_sharp_eq_norm3_one (X : Sym3R) :
    jMul X (jSharp X) = sym3Smul (sym3Norm3 X) sym3One := by
  ext <;> simp only [jMul, jSharp, sym3Smul, sym3One, sym3Norm3] <;> ring

theorem j_sharp_sharp_eq_norm3_smul (X : Sym3R) :
    jSharp (jSharp X) = sym3Smul (sym3Norm3 X) X := by
  ext <;> simp only [jSharp, sym3Smul, sym3Norm3] <;> ring

theorem sym3_euclidean_pos (X Y : Sym3R)
    (h : sym3Add (jMul X X) (jMul Y Y) = sym3Zero) :
    X = sym3Zero ∧ Y = sym3Zero := by
  have ha := congrArg Sym3R.a h
  have hb := congrArg Sym3R.b h
  have hc := congrArg Sym3R.c h
  simp only [sym3Add, jMul, sym3Zero] at ha hb hc
  have hsq : ∀ u v w : ℝ, u * u + v * v + w * w = 0 → u = 0 ∧ v = 0 ∧ w = 0 := by
    intro u v w h0
    have hu : u ^ 2 = 0 := by linarith [sq_nonneg u, sq_nonneg v, sq_nonneg w, show u * u = u ^ 2 by ring, show v * v = v ^ 2 by ring, show w * w = w ^ 2 by ring]
    have hv : v ^ 2 = 0 := by linarith [sq_nonneg u, sq_nonneg v, sq_nonneg w, show u * u = u ^ 2 by ring, show v * v = v ^ 2 by ring, show w * w = w ^ 2 by ring]
    have hw : w ^ 2 = 0 := by linarith [sq_nonneg u, sq_nonneg v, sq_nonneg w, show u * u = u ^ 2 by ring, show v * v = v ^ 2 by ring, show w * w = w ^ 2 by ring]
    exact ⟨sq_eq_zero_iff.mp hu, sq_eq_zero_iff.mp hv, sq_eq_zero_iff.mp hw⟩
  have h6 : ∀ u1 u2 u3 v1 v2 v3 : ℝ,
      u1 * u1 + u2 * u2 + u3 * u3 + (v1 * v1 + v2 * v2 + v3 * v3) = 0 →
      u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0 := by
    intro u1 u2 u3 v1 v2 v3 h0
    have hu0 : u1 * u1 + u2 * u2 + u3 * u3 = 0 := by
      linarith [mul_self_nonneg u1, mul_self_nonneg u2, mul_self_nonneg u3,
                mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
    have hv0 : v1 * v1 + v2 * v2 + v3 * v3 = 0 := by linarith
    rcases hsq u1 u2 u3 hu0 with ⟨h1, h2, h3⟩
    rcases hsq v1 v2 v3 hv0 with ⟨h4, h5, h6'⟩
    exact ⟨h1, h2, h3, h4, h5, h6'⟩
  rcases h6 X.a X.f X.e Y.a Y.f Y.e ha with ⟨hXa, hXf, hXe, hYa, hYf, hYe⟩
  rcases h6 X.f X.b X.d Y.f Y.b Y.d hb with ⟨_, hXb, hXd, _, hYb, hYd⟩
  rcases h6 X.e X.d X.c Y.e Y.d Y.c hc with ⟨_, _, hXc, _, _, hYc⟩
  exact ⟨by ext <;> assumption, by ext <;> assumption⟩

theorem sym3_norm3_congruence (g : Matrix (Fin 3) (Fin 3) ℝ) (X : Sym3R) :
    (g * sym3ToMat X * g.transpose).det = g.det ^ 2 * sym3Norm3 X := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sym3_norm3_eq_det]
  ring

@[ext]
structure Fts1 where
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ

instance : Inhabited Fts1 := ⟨⟨0, 0, 0, 0⟩⟩

def ftsSymp (u v : Fts1) : ℝ :=
  u.a * v.b - u.b * v.a - 3 * (u.x * v.y - u.y * v.x)

def ftsQ4 (u : Fts1) : ℝ :=
  u.a ^ 2 * u.b ^ 2 - 6 * u.a * u.b * u.x * u.y +
  4 * u.a * u.y ^ 3 + 4 * u.b * u.x ^ 3 - 3 * u.x ^ 2 * u.y ^ 2

def ftsDQ4a (u : Fts1) : ℝ :=
  2 * u.a * u.b ^ 2 - 6 * u.b * u.x * u.y + 4 * u.y ^ 3

def ftsDQ4b (u : Fts1) : ℝ :=
  2 * u.a ^ 2 * u.b - 6 * u.a * u.x * u.y + 4 * u.x ^ 3

def ftsDQ4x (u : Fts1) : ℝ :=
  -6 * u.a * u.b * u.y + 12 * u.b * u.x ^ 2 - 6 * u.x * u.y ^ 2

def ftsDQ4y (u : Fts1) : ℝ :=
  -6 * u.a * u.b * u.x + 12 * u.a * u.y ^ 2 - 6 * u.x ^ 2 * u.y

noncomputable def ftsTripleDiag (u : Fts1) : Fts1 where
  a := ftsDQ4b u
  b := -ftsDQ4a u
  x := -(1 / 3 : ℝ) * ftsDQ4y u
  y := (1 / 3 : ℝ) * ftsDQ4x u

theorem fts_symp_skew (u v : Fts1) : ftsSymp u v = -ftsSymp v u := by
  simp only [ftsSymp]; ring

theorem fts_symp_self_zero (u : Fts1) : ftsSymp u u = 0 := by
  simp only [ftsSymp]; ring

theorem fts_triple_pairing_eq_four_q4 (u : Fts1) :
    ftsSymp (ftsTripleDiag u) u = 4 * ftsQ4 u := by
  simp only [ftsSymp, ftsTripleDiag, ftsDQ4a, ftsDQ4b, ftsDQ4x, ftsDQ4y, ftsQ4]
  ring

theorem fts_triple_grad_orthogonal (u : Fts1) :
    ftsDQ4a u * (ftsTripleDiag u).a +
    ftsDQ4b u * (ftsTripleDiag u).b +
    ftsDQ4x u * (ftsTripleDiag u).x +
    ftsDQ4y u * (ftsTripleDiag u).y = 0 := by
  simp only [ftsTripleDiag, ftsDQ4a, ftsDQ4b, ftsDQ4x, ftsDQ4y]
  ring

theorem fts_q4_even (u : Fts1) : ftsQ4 ⟨-u.a, -u.b, -u.x, -u.y⟩ = ftsQ4 u := by
  simp only [ftsQ4]; ring

theorem fts_q4_homog4 (r : ℝ) (u : Fts1) :
    ftsQ4 ⟨r * u.a, r * u.b, r * u.x, r * u.y⟩ = r ^ 4 * ftsQ4 u := by
  simp only [ftsQ4]; ring

@[ext]
structure QcPoint where
  u : Fts1
  s : ℝ

instance : Inhabited QcPoint := ⟨⟨⟨0, 0, 0, 0⟩, 0⟩⟩

def qcNorm (p : QcPoint) : ℝ :=
  ftsQ4 p.u - p.s ^ 2

def qcDelta (p q : QcPoint) : QcPoint :=
  ⟨⟨p.u.a - q.u.a, p.u.b - q.u.b, p.u.x - q.u.x, p.u.y - q.u.y⟩,
   p.s - q.s + ftsSymp p.u q.u⟩

def qcDist (p q : QcPoint) : ℝ :=
  qcNorm (qcDelta p q)

def heisShift (w : Fts1) (c : ℝ) (p : QcPoint) : QcPoint :=
  ⟨⟨p.u.a + w.a, p.u.b + w.b, p.u.x + w.x, p.u.y + w.y⟩,
   p.s + c + ftsSymp w p.u⟩

theorem qc_delta_antisymm (p q : QcPoint) :
    qcDelta p q = ⟨⟨-(qcDelta q p).u.a, -(qcDelta q p).u.b,
                    -(qcDelta q p).u.x, -(qcDelta q p).u.y⟩,
                   -(qcDelta q p).s⟩ := by
  ext <;> simp only [qcDelta, ftsSymp] <;> ring

theorem qc_dist_symm (p q : QcPoint) : qcDist p q = qcDist q p := by
  simp only [qcDist, qcNorm, qcDelta, ftsQ4, ftsSymp]
  ring

theorem qc_dist_self_zero (p : QcPoint) : qcDist p p = 0 := by
  simp only [qcDist, qcNorm, qcDelta, ftsQ4, ftsSymp]
  ring

theorem qc_dist_heisenberg_invariant (w : Fts1) (c : ℝ) (p q : QcPoint) :
    qcDist (heisShift w c p) (heisShift w c q) = qcDist p q := by
  simp only [qcDist, qcNorm, qcDelta, heisShift, ftsQ4, ftsSymp]
  ring

theorem qc_lightcone_euler_scaling (p : QcPoint) :
    ftsDQ4a p.u * p.u.a + ftsDQ4b p.u * p.u.b +
    ftsDQ4x p.u * p.u.x + ftsDQ4y p.u * p.u.y -
    2 * p.s * (2 * p.s) = 4 * qcNorm p := by
  simp only [ftsDQ4a, ftsDQ4b, ftsDQ4x, ftsDQ4y, qcNorm, ftsQ4]
  ring

theorem qc_lightcone_ktilde_covariance (p : QcPoint) :
    let t := ftsTripleDiag p.u
    let ka := -(1 / 2 : ℝ) * t.a + p.s * p.u.a
    let kb := -(1 / 2 : ℝ) * t.b + p.s * p.u.b
    let kx := -(1 / 2 : ℝ) * t.x + p.s * p.u.x
    let ky := -(1 / 2 : ℝ) * t.y + p.s * p.u.y
    let ks := ftsQ4 p.u + p.s ^ 2
    ftsDQ4a p.u * ka + ftsDQ4b p.u * kb +
    ftsDQ4x p.u * kx + ftsDQ4y p.u * ky -
    2 * p.s * ks = 2 * p.s * qcNorm p := by
  simp only [ftsTripleDiag, ftsDQ4a, ftsDQ4b, ftsDQ4x, ftsDQ4y, qcNorm, ftsQ4]
  ring

def so21Gamma (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  match i.val with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![1, 0; 0, -1]
  | _ => !![0, 1; 1, 0]

def so21Eta (i : Fin 3) : ℝ :=
  if i.val = 0 then -1 else 1

theorem so21_fierz_symmetric_vanishes (a b c d : Fin 2) :
    ∑ i : Fin 3,
      so21Eta i *
        (so21Gamma i a b * so21Gamma i c d +
         so21Gamma i b c * so21Gamma i a d +
         so21Gamma i c a * so21Gamma i b d) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_three, so21Eta, so21Gamma]

def minGkDim (dimG1 : ℕ) : ℕ := dimG1 / 2 + 1

theorem min_gk_dim_exceptional :
    minGkDim 4 = 3 ∧
    minGkDim 14 = 8 ∧
    minGkDim 20 = 11 ∧
    minGkDim 32 = 17 ∧
    minGkDim 56 = 29 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem anomaly_6d_octonionic : 28 - 16 + 29 * 9 = 273 := by
  norm_num

def witnessMat3A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
def witnessMat3B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

theorem mat3_real_noncomm : witnessMat3A * witnessMat3B ≠ witnessMat3B * witnessMat3A := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  norm_num [witnessMat3A, witnessMat3B, Matrix.mul_apply, Fin.sum_univ_three] at h01

def witnessMat2A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
def witnessMat2B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

theorem mat2_real_noncomm : witnessMat2A * witnessMat2B ≠ witnessMat2B * witnessMat2A := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [witnessMat2A, witnessMat2B, Matrix.mul_apply, Fin.sum_univ_two] at h01

#print axioms sym3_norm3_eq_det
#print axioms j_mul_comm
#print axioms j_mul_jordan_identity
#print axioms j_mul_sharp_eq_norm3_one
#print axioms j_sharp_sharp_eq_norm3_smul
#print axioms sym3_euclidean_pos
#print axioms sym3_norm3_congruence
#print axioms fts_symp_skew
#print axioms fts_symp_self_zero
#print axioms fts_triple_pairing_eq_four_q4
#print axioms fts_triple_grad_orthogonal
#print axioms fts_q4_even
#print axioms fts_q4_homog4
#print axioms qc_delta_antisymm
#print axioms qc_dist_symm
#print axioms qc_dist_self_zero
#print axioms qc_dist_heisenberg_invariant
#print axioms qc_lightcone_euler_scaling
#print axioms qc_lightcone_ktilde_covariance
#print axioms so21_fierz_symmetric_vanishes
#print axioms min_gk_dim_exceptional
#print axioms anomaly_6d_octonionic
#print axioms mat3_real_noncomm
#print axioms mat2_real_noncomm

end InfoGeometry.PureMath.GunaydinQuasiconformalFTSBridge
