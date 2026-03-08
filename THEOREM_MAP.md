# Witness Asymmetry — Theorem Map

## Overview

Machine-verified formalization supporting three papers:

1. The Axiom Profile of Computation
2. Reflexive Compression Boundaries in Graded Categories
3. Chain Obstructions and Deflation in the Invariant Subspace Problem

93 Lean 4 files. 0 sorry. 0 Classical.choice in standalone axiom profile files.

---

## 1. Core Framework (The Point)

The reflexive object D ≅ [D,D] in a monoidal closed category.
Four equations generating computation from categorical structure.

| File | Key result |
|------|-----------|
| ReflexiveObject.lean | fold/unfold pair, eq3 (fold∘unfold = id), eq4 (unfold∘fold = selfApp) |
| FixedPointCombinator.lean | Y combinator from reflexive structure |
| IdentityLoop.lean | The identity loop: eq3 vs eq4 asymmetry |
| KleeneBridge.lean | Connection to Kleene's recursion theorem |
| LambdaModel.lean | Lambda calculus model from reflexive object |

Tower: Dimension → Convergence → Closure → Computation
(files in Iteration/, Dimension/, Uniqueness/)

---

## 2. Axiom Profile of Computation (Paper 1)

Three-layer partition: ∅ / Markov / EM.

### Standalone axiom profile files

| Layer | File | Theorem | Axioms |
|-------|------|---------|--------|
| 0 | ConstructiveOmega.lean | Y combinator | [] |
| 0 | ConstructiveRecursionTheorem.lean | Kleene recursion | [] |
| 0 | ConstructiveHalting.lean | Halting undecidability | [] |
| 0 | ConstructiveGodelI.lean | Gödel I | [] |
| 0 | ConstructiveGodelII.lean | Gödel II (imports GodelI) | [] |
| 0 | ConstructiveSmn.lean | s-m-n theorem | [] |
| 0 | ConstructiveComposition.lean | Composition | [] |
| 0 | ConstructiveDiagonalLemma.lean | Diagonal lemma | [] |
| 0 | ConstructivePostForward.lean | Post forward | [] |
| 0 | HierarchyProperness.lean | Hierarchy separation (diagonal) | [] |
| 0 | Myhill.lean | Myhill isomorphism | [] |
| 1 | RiceBoundary.lean | Rice (Markov boundary) | [] kernel + MarkovHalting hyp |
| 1 | KleeneNormalForm.lean | Kleene normal form | [] kernel + Markov hyp |
| 1 | RogersBoundary.lean | Rogers totality | [] kernel + Markov hyp |
| 2 | ClassicalPostBackward.lean | Post backward ≡ EM | Classical.choice |
| 2 | RogersIsomorphism.lean | Rogers isomorphism (full) | Classical.choice |
| 2 | CharacterizationTheorem.lean | Characterization | Classical.choice |

### Supporting files

| File | Role |
|------|------|
| Conservativity.lean | All axiom systems conservative over [] |
| ContradictionModes.lean | Negation introduction vs reductio |
| EvidenceModes.lean | Evidence modes across layers |
| Diaconescu.lean | Choice implies EM |
| KripkeCountermodel.lean | Kripke countermodel for EM independence |
| ModalityIndexedTypes.lean | Modality-indexed type structure |
| MyhillBoundary.lean | Myhill axiom boundary analysis |

### Algebra axiom profiles

| Layer | File | Finding |
|-------|------|---------|
| 0 | ConstructiveBezout.lean | Bezout constructive |
| 0 | ConstructiveCRT.lean | Chinese Remainder constructive |
| 0 | ConstructiveLagrange.lean | Lagrange constructive |
| 0 | SylowBoundary.lean | Sylow constructive (finite counting) |
| 2 | MaximalIdealBoundary.lean | Maximal ideals need Choice (Zorn) |
| 2 | VectorSpaceBasisBoundary.lean | Infinite-dim bases need Choice |

**Finding:** The Markov layer is empty in algebra — specific to computation.

---

## 3. Compression Boundaries (Paper 2)

Three-gap decomposition: naming, construction, depth transfer.

### The three gaps

| Gap | Status | Key theorem | File | Axioms |
|-----|--------|------------|------|--------|
| Naming | CLOSED | omega_injective_iff_selfApp_cancels_endo | OmegaAlgebra.lean | [] |
| Construction | CLOSED | cost_omega (linear bound) | ComplexityBoundary.lean | [propext, Quot.sound] |
| Depth transfer | FORCED | binary_growth_gap | StandardModelGap.lean | [propext, Quot.sound] |

### Anti-compression and non-uniformity

| Theorem | File | Says | Axioms |
|---------|------|------|--------|
| graded_anti_compression | AntiCompression.lean | Naming + construction + gap = False | [] |
| graded_non_uniformity | GradedNonUniformity.lean | Uniform iso prevents gap; gap forces non-uniform iso | [] |
| Unit conservativity | AntiCompression.lean | Growth gap is not derivable (countermodel) | [] |
| toy/meso_anti_compression_fires | ToyInstantiation/MesoscopicModel | Growth gap is not inconsistent (models) | [] / cosmetic |

### Standard model bridge

| Theorem | File | Says | Axioms |
|---------|------|------|--------|
| semantic_capacity_lower_bound | StandardModelGap.lean | Direct consequence of table_count axiom (setup, not deep) | [] |
| binary_growth_gap | StandardModelGap.lean | Tower exceeds carrier for binary models | [propext, Quot.sound] |
| PartrecCodeInstance | PartrecCodeInstance.lean | Nat.Partrec.Code as BinaryModel, tower-exponential overhead | Mathlib trio |

### Verification and self-interpretation

| Theorem | File | Says | Axioms |
|---------|------|------|--------|
| roundtrip_zero_depth | ComplexityReflexive.lean | Verification free, extraction unbounded | [] |
| no_bounded_universal_self_interpreter | ComplexityReflexive.lean | No bounded self-evaluator | [] |
| gap_orthogonality | EpiReflexive.lean | Naming and depth are orthogonal gaps | [] |

### Witness asymmetry unification

| Theorem | File | Says | Does NOT say | Axioms |
|---------|------|------|-------------|--------|
| witness_asymmetry_is_universal | WitnessAsymmetry.lean | Logical, polynomial, BLL are three instances of one structure | That the instances are the same theorem | [] |
| poly_collapse_iff_peqnp | WitnessAsymmetry.lean | Polynomial collapse ↔ P = NP (genuine, not rfl) | P = NP is true or false | [] |
| logic_collapse_iff_em | WitnessAsymmetry.lean | Logical collapse ↔ EM (genuine, via dne_iff_em) | — | [] |
| poly_markov_iff_p_eq_np | PolyMarkov.lean | PolyMarkov ↔ P = NP via axiomatized reductions | New traction on separation | [] |

### BLL connection

| Theorem | File | Says | Axioms |
|---------|------|------|--------|
| bll_polynomial_forces_gap | BLLBridge.lean | Polynomial bound on "!" forces growth gap | [] |
| bll_free_bang_no_gap | BLLBridge.lean | Free "!" eliminates growth gap (domains) | [] |

### Barrier diagnostics

| Finding | File | Axioms |
|---------|------|--------|
| Growth gap relativizes (cannot separate P from NP directly) | OracleSemantics.lean | [] |
| Category mismatch with natural proofs (global counting, not truth-table-local) | ConstructiveBarriers.lean | [] |
| Anti-compression gives Shannon envelope but not circuit-specific structure | AC0Parity.lean | [] |

---

## 4. ISP (Paper 3)

### Chain classification and deflation

| Theorem | File | Says | Does NOT say | Axioms |
|---------|------|------|-------------|--------|
| adamek_chain_trivial | InvariantSubspace.lean | Standard ω-chain from ⊥ gives only trivial fixed point | — | [] |
| isp_independent_of_lattice | InvariantSubspace.lean | Both success and failure satisfiable in lattice models | Set-theoretic independence for Hilbert space ISP | [] |
| orbit_nontrivial_if_bounded | InvariantSubspaceOrbits.lean | Bounded orbits give nontrivial fixed points | — | [] |
| deflation_theorem | InvariantSubspaceDeep.lean | Pre-fixed + deflation non-collapse → nontrivial fixed point | ISP is resolved | [] |
| chain_classification | InvariantSubspaceDeep.lean | Extremal chains trivial, intermediate orbits uniquely viable | — | [] |
| lattice_ivt | InvariantSubspaceDeep.lean | Post-fixed below pre-fixed → fixed point in interval | — | [] |
| dcc_theorem | InvariantSubspaceDeep.lean | DCC + non-nilpotent → ISP | — | [] |

### Operator bridge

| Theorem | File | Says | Axioms |
|---------|------|------|--------|
| compact → DCC deflation | ISPOperatorBridge.lean | Compact operators satisfy deflation path | axiomatized |
| normal → spectral | ISPOperatorBridge.lean | Normal operators satisfy spectral path | axiomatized |
| poly-compact recovery | ISPOperatorBridge.lean | Polynomial-compact follows compact path | axiomatized |
| 3 non-example models | ISPOperatorBridge.lean | Hypotheses are necessary, not just sufficient | [] |

---

## 5. What Is NOT Claimed

- P ≠ NP is not proved
- The Hodge conjecture is not addressed in this repo
- BSD is not addressed in this repo
- The ISP for Hilbert spaces is not resolved
- The framework does not produce new circuit lower bounds
- The independence results are model-theoretic (abstract lattice), not set-theoretic
- PolyMarkov ↔ P = NP is a structural identification, not new traction on separation
- The Lomonosov recovery is an order-theoretic abstraction, not a re-proof of the analytic theorem
- semantic_capacity_lower_bound is a direct consequence of the model axiom, not a deep theorem
- The deflation non-collapse condition is not claimed to be easy to verify for general operators

---

## Reproducibility

```
Lean version: [see lean-toolchain]
Mathlib commit: [see lake-manifest.json]
Build: lake build
Expected: 0 errors, 0 sorry
Axiom verification: see AXIOM_VERIFICATION.md
```
