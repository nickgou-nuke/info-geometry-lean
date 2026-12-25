/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.TransformerBlock
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.LLM.MaskedTransformerBlock
import InfoGeometry.LLM.TransformerArchitecture
import InfoGeometry.LLM.ThermodynamicSwitching
import InfoGeometry.LLM.AllTopThermodynamicRouter
import InfoGeometry.LLM.AllTopThermodynamicTransformer
import InfoGeometry.LLM.TransformerPhysicsEngine
import InfoGeometry.LLM.HypothesisScaffold70
import InfoGeometry.LLM.KreinAttentionEnergy
import InfoGeometry.LLM.ScalarThermoBridge
import InfoGeometry.LLM.DiscreteRouterBayesStep
import InfoGeometry.LLM.DiscreteRouterBayesRegularizationBridge
import InfoGeometry.LLM.DiscreteRouterHestenesPathBridge
import InfoGeometry.LLM.ProofSamplingShadow
import InfoGeometry.LLM.CompilerRosetta
import InfoGeometry.LLM.RouterFreeEnergyBridge
import InfoGeometry.LLM.CliffordCantorGraphRouting
import InfoGeometry.LLM.KMSSoftmaxBridge
import InfoGeometry.LLM.MirrorPhaseCuntzAttention
import InfoGeometry.LLM.MirrorPhaseCrystalBridge
import InfoGeometry.LLM.WallpaperMirrorAttentionBridge
import InfoGeometry.LLM.SpectralToken
import InfoGeometry.LLM.PinCPTBridge
import InfoGeometry.LLM.SpinPinTransformerLayer
import InfoGeometry.LLM.Llama4SpinSpec
import InfoGeometry.LLM.Llama4PythonBlockSpec
import InfoGeometry.LLM.PromptDefectRegularization
import InfoGeometry.LLM.TrialityMoE
import InfoGeometry.LLM.SinkhornDefectFlow
import InfoGeometry.LLM.AttentionEntropyProductionFlow
import InfoGeometry.LLM.AttentionSquareRootFisherBridge
import InfoGeometry.LLM.ChiralQuantumTransformerCapstone
import InfoGeometry.LLM.ChiralQuantumTransformerAudit
import InfoGeometry.LLM.QuantumTransformerFoundations
import InfoGeometry.LLM.QuantumTransformerFoundationsAudit
import InfoGeometry.LLM.QuantumTransformerColimitBridge
import InfoGeometry.LLM.QuantumTransformerColimitAudit
import InfoGeometry.LLM.FiniteVectorSpinKernel
import InfoGeometry.LLM.SpinTransformerMeanField
import InfoGeometry.LLM.SpinTransformerPathEntropy
import InfoGeometry.LLM.SpinTransformerFixedPoint
import InfoGeometry.LLM.SpinTransformerQuenchRelax
import InfoGeometry.LLM.SphericalVMFExponentialFamily
import InfoGeometry.LLM.SphericalVMFFieldDerivatives
import InfoGeometry.LLM.ContinuousMeanFieldClosure
import InfoGeometry.LLM.LanguageSymmetryRepresentationGeometryPoset
import InfoGeometry.LLM.GaloisQuotientNonAbelianFourierPoset
import InfoGeometry.LLM.EdgeMask
import InfoGeometry.LLM.ReadoutWitness
import InfoGeometry.LLM.ParseMarginals
import InfoGeometry.LLM.AlignmentLogPartitionFisher
import InfoGeometry.LLM.CausalNGramMemory
import InfoGeometry.LLM.CyclicAlignment
import InfoGeometry.LLM.FiniteParse
import InfoGeometry.LLM.GrammarAttention
import InfoGeometry.LLM.MaskedBirkhoff
import InfoGeometry.LLM.JointParseAlignment
import InfoGeometry.LLM.ParseAlignment
import InfoGeometry.LLM.ParseSemantics
import InfoGeometry.LLM.WordGNS
import InfoGeometry.LLM.BalancedParseGNS
import InfoGeometry.LLM.AttentionTransportBridge
import InfoGeometry.LLM.ReadoutTransport
import InfoGeometry.LLM.TransportAlignment
import InfoGeometry.Canonical.Attention
import InfoGeometry.Canonical.AttentionEuclidean
import InfoGeometry.Canonical.AttentionSplit
import InfoGeometry.Canonical.FormalScaffold
import InfoGeometry.Canonical.GrandCanonicalExperts
import InfoGeometry.Canonical.LorentzianRouting
import InfoGeometry.Canonical.Triality

namespace InfoGeometry

/-!
# InfoGeometry.LLM

Unified entrypoint for LLM-oriented formalization layers:
- thermodynamic attention and context windows
- Euclidean and Lorentzian/split attention variants
- geometric multi-head attention and output projection
- canonical transformer-block scaffold (attention + residual + normalization + MLP)
- causal-mask transformer interface
- Riemannian natural gradient flow and simplex PL dissipation
- discrete vector-spin Markov kernels and mean-field dynamics
- non-reciprocal housekeeping entropy production proxies
- finite quench trajectories vs infinite-horizon fixed points
- equivariant helper Gramians and exact finite Fourier–Walsh language kernels
- cyclotomic frequency orbits, subgroup compression variance, and dihedral Fourier blocks
-/

end InfoGeometry
