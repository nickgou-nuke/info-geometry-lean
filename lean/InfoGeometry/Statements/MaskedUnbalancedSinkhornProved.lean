/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Statements.MaskedUnbalancedSinkhornStatement
import InfoGeometry.Inference.MaskedUnbalancedSinkhornGNMTF

/-!
# Verified Bridge: Masked Unbalanced Sinkhorn, Convolved Dictionaries & Backfitted NMU
-/

namespace InfoGeometry.Statements

open InfoGeometry.Inference.MaskedUnbalancedSinkhornGNMTF
open InfoGeometry.Inference.LatentCoincidenceTriFactor

theorem masked_unbalanced_sinkhorn_proved : MaskedUnbalancedSinkhornClaim := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B E S u v hS a b hE
    simpa [diagScale] using diagScale_preserves_mask u v hS a b hE
  · intro I KIdx A _ _ _ K W hKnn hKsum hWnn hWsum
    exact convolveDict_isColStochastic ⟨hKnn, hKsum⟩ ⟨hWnn, hWsum⟩
  · intro I J A B _ _ _ _ M U S V a₀ b₀ s' hcap i j
    simpa [latentCoincidence, replaceEdge] using
      backfit_preserves_underapprox M U S V a₀ b₀ s' hcap i j

end InfoGeometry.Statements
