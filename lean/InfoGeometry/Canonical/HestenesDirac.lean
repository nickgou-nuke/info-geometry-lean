/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Hestenes
import InfoGeometry.Canonical.BottDirac

namespace InfoGeometry.Canonical.HestenesDirac

open scoped TensorProduct

open InfoGeometry.Clifford
open InfoGeometry.Krein
open InfoGeometry.Canonical.BottDirac

set_option autoImplicit false

noncomputable section

theorem pseudoscalar_rep_is_spectral_epsilon
    {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    InfoGeometry.Krein.cl11Rep (E := E) InfoGeometry.Clifford.Hestenes.Pseudoscalar
      = InfoGeometry.Krein.spectral_epsilon (E := E) := by
  simpa using (InfoGeometry.Clifford.Hestenes.cl11Rep_pseudoscalar_eq_spectral_epsilon (E := E))

theorem pseudoscalar_rep_is_involutive
    {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    (InfoGeometry.Krein.cl11Rep (E := E) InfoGeometry.Clifford.Hestenes.Pseudoscalar).comp
      (InfoGeometry.Krein.cl11Rep (E := E) InfoGeometry.Clifford.Hestenes.Pseudoscalar)
      = (ContinuousLinearMap.id ℝ (DoubledSpace E)) := by
  simpa using (InfoGeometry.Clifford.Hestenes.cl11Rep_pseudoscalar_comp_self (E := E))

noncomputable def hestenesDirac
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Dn : Endomorphism F) : Endomorphism (DoubledSpace E ⊗[ℝ] F) :=
  cl11BottDirac (E := E) Dn

theorem hestenesDirac_apply_tmul
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Dn : Endomorphism F) (u : DoubledSpace E) (v : F) :
    hestenesDirac (E := E) (F := F) Dn (u ⊗ₜ[ℝ] v)
      = modular_j (E := E) u ⊗ₜ[ℝ] v + spectral_epsilon (E := E) u ⊗ₜ[ℝ] Dn v := by
  simpa [hestenesDirac] using
    (InfoGeometry.Canonical.BottDirac.cl11BottDirac_apply_tmul (E := E) (F := F) Dn u v)

theorem hestenesDirac_sq_apply_tmul
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Dn : Endomorphism F) (u : DoubledSpace E) (v : F) :
    ((hestenesDirac (E := E) (F := F) Dn).comp (hestenesDirac (E := E) (F := F) Dn))
      (u ⊗ₜ[ℝ] v) = u ⊗ₜ[ℝ] v + u ⊗ₜ[ℝ] Dn (Dn v) := by
  simpa [hestenesDirac] using
    (InfoGeometry.Canonical.BottDirac.cl11_bottDirac_sq_apply_tmul (E := E) (F := F) Dn u v)

theorem hestenesDirac_sq_eq_tensor_id_add_tensor_dirac_sq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Dn : Endomorphism F) :
    (hestenesDirac (E := E) (F := F) Dn).comp
      (hestenesDirac (E := E) (F := F) Dn)
      =
    (TensorProduct.map
      (LinearMap.id : Endomorphism (DoubledSpace E)) (LinearMap.id : Endomorphism F))
      +
    (TensorProduct.map
      (LinearMap.id : Endomorphism (DoubledSpace E)) (Dn.comp Dn)) := by
  simpa [hestenesDirac] using
    (InfoGeometry.Canonical.BottDirac.cl11_bottDirac_sq_eq_tensor_id_add_tensor_dirac_sq
      (E := E) (F := F) Dn)

end

end InfoGeometry.Canonical.HestenesDirac
