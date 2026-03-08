-- witness-asymmetry: Machine-verified formalization of the witness-extraction
-- asymmetry across logic, complexity, and algebra.

-- Substrate-independent specification
import FixedPoint.Specification.SubstrateIndependent

-- Uniqueness of the fixed-point endofunctor
import FixedPoint.Uniqueness.RightAdjointUnique
import FixedPoint.Uniqueness.MonoidalUniqueness
import FixedPoint.Uniqueness.TerminalCharacterization
import FixedPoint.Uniqueness.SelfIndexedTerminalProperty
import FixedPoint.Uniqueness.CoherentSelfIndexing
import FixedPoint.Uniqueness.DensityPropagation

-- Iteration and divergence
import FixedPoint.Iteration.AdamekChain
import FixedPoint.Iteration.FinSetDivergence
import FixedPoint.Iteration.InitialChain
import FixedPoint.Iteration.ChainShift
import FixedPoint.Iteration.AdamekTheorem
import FixedPoint.Iteration.AdamekConnection
import FixedPoint.Iteration.InitialAlgebraInduction
import FixedPoint.Iteration.TowerMorphism
import FixedPoint.Iteration.TowerMorphismInstances
import FixedPoint.Iteration.TowerMorphismDistinct
import FixedPoint.Iteration.TowerInitiality

-- Dimension
import FixedPoint.Dimension.TruncationLevel
import FixedPoint.Dimension.IncrementDimension
import FixedPoint.Dimension.Stabilization
import FixedPoint.Dimension.GradedFiltration
import FixedPoint.Dimension.DimensionIncrement
import FixedPoint.Dimension.DivergenceWitnesses
import FixedPoint.Dimension.MethodResultConvergence
import FixedPoint.Dimension.ConvergenceCriterion
import FixedPoint.Dimension.DimensionalDissolution
import FixedPoint.Dimension.DimensionTowerChain

-- Reflexive object framework
import FixedPoint.Reflexive.ReflexiveObject
import FixedPoint.Reflexive.FixedPointCombinator
import FixedPoint.Reflexive.Containerization
import FixedPoint.Reflexive.IdentityLoop
import FixedPoint.Reflexive.LambdaModel
import FixedPoint.Reflexive.KleeneBridge
import FixedPoint.Reflexive.SelfIndexedComputation
import FixedPoint.Reflexive.KleeneDerivation

-- Accessibility
import FixedPoint.Accessibility.RightAdjointAccessible

-- Theory definitions
import FixedPoint.Theories.EssentiallyAlgebraic

-- Boardman-Vogt
import FixedPoint.Tensor.BoardmanVogt

-- Substrate instance
import FixedPoint.Instances.ModuleCatSubstrate

-- Triforce
import FixedPoint.Triforce

-- Paper 2: Axiom Profile of Computation (standalone computability files)
import FixedPoint.ChurchTuring.ConstructiveOmega
import FixedPoint.ChurchTuring.ConstructiveRecursionTheorem
import FixedPoint.ChurchTuring.ConstructiveHalting
import FixedPoint.ChurchTuring.ConstructiveGodelI
import FixedPoint.ChurchTuring.ConstructiveGodelII
import FixedPoint.ChurchTuring.ConstructiveSmn
import FixedPoint.ChurchTuring.ConstructiveComposition
import FixedPoint.ChurchTuring.ConstructiveDiagonalLemma
import FixedPoint.ChurchTuring.ConstructivePostForward
import FixedPoint.ChurchTuring.HierarchyProperness
import FixedPoint.ChurchTuring.RiceBoundary
import FixedPoint.ChurchTuring.KleeneNormalForm
import FixedPoint.ChurchTuring.RogersBoundary
import FixedPoint.ChurchTuring.RogersIsomorphism
import FixedPoint.ChurchTuring.ClassicalPostBackward
import FixedPoint.ChurchTuring.Myhill
import FixedPoint.ChurchTuring.MyhillBoundary
import FixedPoint.ChurchTuring.CharacterizationTheorem
import FixedPoint.ChurchTuring.ContradictionModes
import FixedPoint.ChurchTuring.EvidenceModes
import FixedPoint.ChurchTuring.Conservativity
import FixedPoint.ChurchTuring.Diaconescu
import FixedPoint.ChurchTuring.KripkeCountermodel
import FixedPoint.ChurchTuring.ModalityIndexedTypes

-- Paper 3: Compression Boundaries (graded categories)
import FixedPoint.ChurchTuring.OmegaAlgebra
import FixedPoint.ChurchTuring.ComplexityBoundary
import FixedPoint.ChurchTuring.ComplexityReflexive
import FixedPoint.ChurchTuring.EpiReflexive
import FixedPoint.ChurchTuring.AntiCompression
import FixedPoint.ChurchTuring.ToyInstantiation
import FixedPoint.ChurchTuring.MesoscopicModel
import FixedPoint.ChurchTuring.GradedNonUniformity
import FixedPoint.ChurchTuring.StandardModelGap
import FixedPoint.ChurchTuring.PartrecCodeInstance
import FixedPoint.ChurchTuring.ModulationSeparation
import FixedPoint.ChurchTuring.IncompletenessStratification
import FixedPoint.ChurchTuring.BLLBridge
import FixedPoint.ChurchTuring.PolyMarkov
import FixedPoint.ChurchTuring.WitnessAsymmetry
import FixedPoint.ChurchTuring.ConstructiveBarriers
import FixedPoint.ChurchTuring.OracleSemantics
import FixedPoint.ChurchTuring.AC0Parity

-- Paper 4: ISP (chain obstructions and deflation)
import FixedPoint.ChurchTuring.InvariantSubspace
import FixedPoint.ChurchTuring.InvariantSubspaceOrbits
import FixedPoint.ChurchTuring.InvariantSubspaceDeep
import FixedPoint.ChurchTuring.ISPOperatorBridge

-- Algebra axiom profiles: standalone measurement files
-- (not imported here to avoid namespace conflicts with Mathlib -- verified independently)
-- See FixedPoint/AlgebraAxiomProfiles/*.lean
