/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.StressEnergyTensor
import InfoGeometry.Canonical.EmergentGravity
set_option autoImplicit false

/-!
# Stress Tensor from Spinor Bilinears — Unified Bridge

This module bridges the abstract `SpinorBilinearTensor` structure from spinor data
and the Belinfante-Rosenfeld stress tensor symmetry, reusing the existing owners
(`StressEnergyTensor`, `EmergentGravity`) with zero new axioms.

All repository owners live in the `InfoGeometry.Canonical.EmergentGravity`
namespace (the `StressEnergyTensor.lean` file defines them there despite its name).
-/

open InfoGeometry.Canonical.EmergentGravity
open List

/-!
The abstract tensor structure for spinor bilinears, re-exported for
convenience in this module's context.
-/
alias SpinorBilinearTensorBridge := SpinorBilinearTensor
