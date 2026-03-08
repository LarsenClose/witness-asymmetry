# Axiom Verification Report

**Repository:** witness-asymmetry
**Date:** 2026-03-08
**Lean version:** leanprover/lean4:v4.28.0
**Method:** `Lean.collectAxioms` metaprogram (4 parallel batches via `Lean.Elab.Command`)
**Build:** 3469 jobs, 0 errors

## Summary

| Metric | Count |
|--------|-------|
| Total declarations verified | 3179 |
| Kind: def | 1613 |
| Kind: induct | 128 |
| Kind: thm | 1438 |
| Layer 0 | 2445 |
| Layer 2 | 734 |
| **sorry** | **0** |

## Key Results

| Declaration | Kind | Axioms | Profile |
|-------------|------|--------|--------|
| `AntiCompression.graded_anti_compression` | thm | (none) | Layer 0 |
| `AntiCompression.anti_compression_false` | thm | (none) | Layer 0 |
| `StandardModelGap.binary_growth_gap` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.standard_model_nonuniform` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.semantic_capacity_lower_bound` | thm | (none) | Layer 0 |
| `PolyMarkov.poly_markov_iff_p_eq_np` | thm | (none) | Layer 0 |
| `PolyMarkov.polymarkov_consistent` | thm | Quot.sound, propext | Layer 0 |
| `WitnessAsymmetry.poly_markov_iff_p_eq_np` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.witness_asymmetry_is_universal` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.witness_asymmetry_summary` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.compact_isp` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.normal_isp` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.general_isp` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.classification_exhaustive` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.postfixed_insufficient_for_isp` | thm | propext | Layer 0 |
| `ISPOperatorBridge.nonexamples_independent` | thm | propext | Layer 0 |
| `InvariantSubspaceDeep.deflation_theorem` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflation_gives_isp` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.lattice_ivt` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.isp_independent_deep` | thm | propext | Layer 0 |
| `InvariantSubspace.isp_independent_of_lattice` | thm | (none) | Layer 0 |
| `InvariantSubspace.adamek_chain_trivial` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbit_nontrivial_if_bounded` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbit_isp_independent` | thm | propext | Layer 0 |
| `PostForward.post_forward` | thm | (none) | Layer 0 |
| `PostBackward.post_backward_em` | thm | (none) | Layer 0 |
| `HierarchyProperness.hierarchy_proper` | thm | (none) | Layer 0 |
| `Conservativity.constructive_witness` | thm | (none) | Layer 0 |

## ISP Classical.choice Elimination

The following independence theorems previously required `Classical.choice` due to
overspecified lattice typeclasses. After splitting each lattice class into Core
(finite ops) and Full (extends Core with omega_sup), the countermodel instances
no longer trigger LPO:

| Theorem | Before | After |
|---------|--------|-------|
| `InvariantSubspaceOrbits.orbit_isp_independent` | Classical.choice, Quot.sound, propext | propext |
| `InvariantSubspaceDeep.isp_independent_deep` | Classical.choice, Quot.sound, propext | propext |
| `ISPOperatorBridge.nonexamples_independent` | Classical.choice, Quot.sound, propext | propext |

## Full Verification Table

| Declaration | Kind | Axioms | Profile |
|-------------|------|--------|--------|
| `AC0Parity.AC0Circuit` | induct | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.casesOn` | def | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.ctorIdx` | def | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.depth` | def | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.eval` | def | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.mk.inj` | thm | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.mk.injEq` | thm | propext | Layer 0 |
| `AC0Parity.AC0Circuit.mk.noConfusion` | def | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.noConfusion` | def | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.noConfusionType` | def | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.recOn` | def | (none) | Layer 0 |
| `AC0Parity.AC0Circuit.size` | def | (none) | Layer 0 |
| `AC0Parity.AC0Family` | induct | (none) | Layer 0 |
| `AC0Parity.AC0Family.casesOn` | def | (none) | Layer 0 |
| `AC0Parity.AC0Family.circuits` | def | (none) | Layer 0 |
| `AC0Parity.AC0Family.ctorIdx` | def | (none) | Layer 0 |
| `AC0Parity.AC0Family.depth` | def | (none) | Layer 0 |
| `AC0Parity.AC0Family.depth_bound` | thm | (none) | Layer 0 |
| `AC0Parity.AC0Family.mk.congr_simp` | thm | (none) | Layer 0 |
| `AC0Parity.AC0Family.mk.inj` | thm | (none) | Layer 0 |
| `AC0Parity.AC0Family.mk.injEq` | thm | propext | Layer 0 |
| `AC0Parity.AC0Family.mk.noConfusion` | def | (none) | Layer 0 |
| `AC0Parity.AC0Family.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `AC0Parity.AC0Family.noConfusion` | def | (none) | Layer 0 |
| `AC0Parity.AC0Family.noConfusionType` | def | (none) | Layer 0 |
| `AC0Parity.AC0Family.recOn` | def | (none) | Layer 0 |
| `AC0Parity.AC0ParityDiagnostic` | induct | (none) | Layer 0 |
| `AC0Parity.AC0ParityDiagnostic.casesOn` | def | (none) | Layer 0 |
| `AC0Parity.AC0ParityDiagnostic.parity_maximal` | thm | (none) | Layer 0 |
| `AC0Parity.AC0ParityDiagnostic.recOn` | def | (none) | Layer 0 |
| `AC0Parity.AC0ParityDiagnostic.shannon_component` | thm | (none) | Layer 0 |
| `AC0Parity.AC0ParityDiagnostic.structural_input` | thm | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme` | induct | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme.casesOn` | def | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme.ctorIdx` | def | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme.desc_bound` | def | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme.desc_bound_mono` | thm | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme.mk.inj` | thm | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme.mk.injEq` | thm | propext | Layer 0 |
| `AC0Parity.DescriptionScheme.mk.noConfusion` | def | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme.noConfusion` | def | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme.noConfusionType` | def | (none) | Layer 0 |
| `AC0Parity.DescriptionScheme.recOn` | def | (none) | Layer 0 |
| `AC0Parity.HasGrowthGap` | def | (none) | Layer 0 |
| `AC0Parity.LowSensitivity` | induct | (none) | Layer 0 |
| `AC0Parity.LowSensitivity.bound` | def | (none) | Layer 0 |
| `AC0Parity.LowSensitivity.casesOn` | def | (none) | Layer 0 |
| `AC0Parity.LowSensitivity.ctorIdx` | def | (none) | Layer 0 |
| `AC0Parity.LowSensitivity.mk.inj` | thm | (none) | Layer 0 |
| `AC0Parity.LowSensitivity.mk.injEq` | thm | propext | Layer 0 |
| `AC0Parity.LowSensitivity.mk.noConfusion` | def | (none) | Layer 0 |
| `AC0Parity.LowSensitivity.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `AC0Parity.LowSensitivity.noConfusion` | def | (none) | Layer 0 |
| `AC0Parity.LowSensitivity.noConfusionType` | def | (none) | Layer 0 |
| `AC0Parity.LowSensitivity.recOn` | def | (none) | Layer 0 |
| `AC0Parity.LowSensitivity.sensitivity_le` | thm | (none) | Layer 0 |
| `AC0Parity.PolyBound` | induct | (none) | Layer 0 |
| `AC0Parity.PolyBound.C` | def | (none) | Layer 0 |
| `AC0Parity.PolyBound.casesOn` | def | (none) | Layer 0 |
| `AC0Parity.PolyBound.ctorIdx` | def | (none) | Layer 0 |
| `AC0Parity.PolyBound.eval` | def | (none) | Layer 0 |
| `AC0Parity.PolyBound.eval.eq_1` | thm | (none) | Layer 0 |
| `AC0Parity.PolyBound.eval_mono` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.PolyBound.k` | def | (none) | Layer 0 |
| `AC0Parity.PolyBound.mk.inj` | thm | (none) | Layer 0 |
| `AC0Parity.PolyBound.mk.injEq` | thm | propext | Layer 0 |
| `AC0Parity.PolyBound.mk.noConfusion` | def | (none) | Layer 0 |
| `AC0Parity.PolyBound.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `AC0Parity.PolyBound.noConfusion` | def | (none) | Layer 0 |
| `AC0Parity.PolyBound.noConfusionType` | def | (none) | Layer 0 |
| `AC0Parity.PolyBound.recOn` | def | (none) | Layer 0 |
| `AC0Parity.PolySizeAC0` | def | (none) | Layer 0 |
| `AC0Parity.ac0_counting_gap` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.bxor` | def | (none) | Layer 0 |
| `AC0Parity.bxor.match_1` | def | (none) | Layer 0 |
| `AC0Parity.bxor_assoc` | thm | (none) | Layer 0 |
| `AC0Parity.bxor_comm` | thm | (none) | Layer 0 |
| `AC0Parity.bxor_false` | thm | (none) | Layer 0 |
| `AC0Parity.bxor_true` | thm | (none) | Layer 0 |
| `AC0Parity.diagnostic_witness` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.exp_beats_poly` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.exp_mul_dominates_pow` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.flipBit` | def | (none) | Layer 0 |
| `AC0Parity.flipBit_eq` | thm | propext | Layer 0 |
| `AC0Parity.flipBit_flipBit` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.flipBit_ne` | thm | propext | Layer 0 |
| `AC0Parity.growth_gap_implies_hard_function` | thm | (none) | Layer 0 |
| `AC0Parity.numBoolFn` | def | (none) | Layer 0 |
| `AC0Parity.parity` | def | (none) | Layer 0 |
| `AC0Parity.parity_flips` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.parity_not_in_polysizeAC0` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.parity_not_low_sensitivity` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.parity_sensIndicator` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.parity_sensitivity_eq` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.pointSensitivity` | def | (none) | Layer 0 |
| `AC0Parity.pointSensitivityAux` | def | (none) | Layer 0 |
| `AC0Parity.pointSensitivityAux.eq_def` | thm | (none) | Layer 0 |
| `AC0Parity.pointSensitivityAux_le` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.pointSensitivity_le` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.sensIndicator` | def | (none) | Layer 0 |
| `AC0Parity.sensIndicator.congr_simp` | thm | (none) | Layer 0 |
| `AC0Parity.sensIndicator_le_one` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.shannon_gap` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.shannon_gap_existential` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.trivialAC0` | def | (none) | Layer 0 |
| `AC0Parity.trivialAC0.eq_1` | thm | (none) | Layer 0 |
| `AC0Parity.trivialAC0_low_sensitivity` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.trivialAC0_polysize` | thm | propext | Layer 0 |
| `AC0Parity.trivialAC0_sensitivity` | thm | propext | Layer 0 |
| `AC0Parity.two_pow_gt_self` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.two_pow_gt_self.match_1_1` | def | (none) | Layer 0 |
| `AC0Parity.two_pow_mono` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.two_pow_pos` | thm | propext | Layer 0 |
| `AC0Parity.two_pow_strict_mono` | thm | Quot.sound, propext | Layer 0 |
| `AC0Parity.xorFold` | def | (none) | Layer 0 |
| `AC0Parity.xorFold.eq_def` | thm | (none) | Layer 0 |
| `AC0Parity.xorFold.match_1` | def | (none) | Layer 0 |
| `AC0Parity.xorFold_flipBit` | thm | Quot.sound, propext | Layer 0 |
| `AntiCompression.AntiCompressionIngredients` | induct | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.N_End` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.N_L` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.casesOn` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.ctorIdx` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.gap_witness` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.growth_gap` | thm | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.injection_bound` | thm | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.mk.inj` | thm | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.mk.injEq` | thm | propext | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.mk.noConfusion` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.noConfusion` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.noConfusionType` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.overhead` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.recOn` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.reflData` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionIngredients.selfApp_epi` | thm | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema` | induct | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.N_End` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.N_L` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.casesOn` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.ctorIdx` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.growth_gap` | thm | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.growth_gap_witness` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.injection_bound` | thm | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.mk.inj` | thm | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.mk.injEq` | thm | propext | Layer 0 |
| `AntiCompression.AntiCompressionSchema.mk.noConfusion` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.noConfusion` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.noConfusionType` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.overhead` | def | (none) | Layer 0 |
| `AntiCompression.AntiCompressionSchema.recOn` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData` | induct | (none) | Layer 0 |
| `AntiCompression.GradedReflData.N_End` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.N_L` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.casesOn` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.ctorIdx` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.grade_overhead` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.injection_bound_from_epi` | thm | (none) | Layer 0 |
| `AntiCompression.GradedReflData.mk.inj` | thm | (none) | Layer 0 |
| `AntiCompression.GradedReflData.mk.injEq` | thm | propext | Layer 0 |
| `AntiCompression.GradedReflData.mk.noConfusion` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `AntiCompression.GradedReflData.noConfusion` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.noConfusionType` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.omega_grade_transfer` | thm | (none) | Layer 0 |
| `AntiCompression.GradedReflData.recOn` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.refl` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.sem_grade` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.struct_grade_of_omega` | def | (none) | Layer 0 |
| `AntiCompression.GradedReflData.toReflData` | def | (none) | Layer 0 |
| `AntiCompression.HasGrowthGap` | def | (none) | Layer 0 |
| `AntiCompression.IsEpi` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat` | induct | (none) | Layer 0 |
| `AntiCompression.ReflCat.Hom` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.assoc` | thm | (none) | Layer 0 |
| `AntiCompression.ReflCat.casesOn` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.ccomp` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.cid` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.comp_id` | thm | (none) | Layer 0 |
| `AntiCompression.ReflCat.ctorIdx` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.cur` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.cur_unc` | thm | (none) | Layer 0 |
| `AntiCompression.ReflCat.id_comp` | thm | (none) | Layer 0 |
| `AntiCompression.ReflCat.ihom` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.mk.noConfusion` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.noConfusion` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.noConfusionType` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.recOn` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.tensor` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.unc` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.unc_cur` | thm | (none) | Layer 0 |
| `AntiCompression.ReflCat.unc_nat` | thm | (none) | Layer 0 |
| `AntiCompression.ReflCat.wL` | def | (none) | Layer 0 |
| `AntiCompression.ReflCat.wL_comp` | thm | (none) | Layer 0 |
| `AntiCompression.ReflCat.wL_id` | thm | (none) | Layer 0 |
| `AntiCompression.ReflData` | induct | (none) | Layer 0 |
| `AntiCompression.ReflData.bwd` | def | (none) | Layer 0 |
| `AntiCompression.ReflData.bwd_fwd` | thm | (none) | Layer 0 |
| `AntiCompression.ReflData.casesOn` | def | (none) | Layer 0 |
| `AntiCompression.ReflData.ctorIdx` | def | (none) | Layer 0 |
| `AntiCompression.ReflData.fwd` | def | (none) | Layer 0 |
| `AntiCompression.ReflData.fwd_bwd` | thm | (none) | Layer 0 |
| `AntiCompression.ReflData.mk.inj` | thm | (none) | Layer 0 |
| `AntiCompression.ReflData.mk.injEq` | thm | propext | Layer 0 |
| `AntiCompression.ReflData.mk.noConfusion` | def | (none) | Layer 0 |
| `AntiCompression.ReflData.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `AntiCompression.ReflData.noConfusion` | def | (none) | Layer 0 |
| `AntiCompression.ReflData.noConfusionType` | def | (none) | Layer 0 |
| `AntiCompression.ReflData.recOn` | def | (none) | Layer 0 |
| `AntiCompression.anti_compression_false` | thm | (none) | Layer 0 |
| `AntiCompression.anti_compression_from_parts` | thm | (none) | Layer 0 |
| `AntiCompression.conservativity_witness` | thm | (none) | Layer 0 |
| `AntiCompression.cur_injective` | thm | (none) | Layer 0 |
| `AntiCompression.fwd_mono` | thm | (none) | Layer 0 |
| `AntiCompression.graded_anti_compression` | thm | (none) | Layer 0 |
| `AntiCompression.graded_anti_compression'` | thm | (none) | Layer 0 |
| `AntiCompression.graded_schema_of_epi` | def | (none) | Layer 0 |
| `AntiCompression.growth_gap_propagates` | thm | (none) | Layer 0 |
| `AntiCompression.growth_gap_refutes_injection` | thm | (none) | Layer 0 |
| `AntiCompression.ingredients_false` | thm | (none) | Layer 0 |
| `AntiCompression.instReflCatUnit` | def | (none) | Layer 0 |
| `AntiCompression.no_growth_gap_from_injection_bound` | thm | (none) | Layer 0 |
| `AntiCompression.no_growth_gap_iff_injection_ok` | thm | (none) | Layer 0 |
| `AntiCompression.no_growth_gap_iff_injection_ok.match_1_1` | def | (none) | Layer 0 |
| `AntiCompression.no_growth_gap_iff_injection_ok.match_1_3` | def | (none) | Layer 0 |
| `AntiCompression.omega` | def | (none) | Layer 0 |
| `AntiCompression.omega_eq_implies_post_selfApp_eq` | thm | (none) | Layer 0 |
| `AntiCompression.omega_fixed_point` | thm | (none) | Layer 0 |
| `AntiCompression.omega_injective_of_selfApp_epi` | thm | (none) | Layer 0 |
| `AntiCompression.pair_ab_consistent` | thm | (none) | Layer 0 |
| `AntiCompression.reflexiveCurry` | def | (none) | Layer 0 |
| `AntiCompression.selfApp` | def | (none) | Layer 0 |
| `AntiCompression.selfApp_trivial_epi` | thm | (none) | Layer 0 |
| `AntiCompression.trivial_fixed_point` | thm | (none) | Layer 0 |
| `AntiCompression.trivial_no_growth_gap` | thm | (none) | Layer 0 |
| `AntiCompression.trivial_no_growth_gap.match_1_1` | def | (none) | Layer 0 |
| `AntiCompression.trivial_omega_eq` | thm | (none) | Layer 0 |
| `AntiCompression.trivial_omega_injective` | thm | (none) | Layer 0 |
| `AntiCompression.unc_injective` | thm | (none) | Layer 0 |
| `BLLBridge.BLLModel` | induct | (none) | Layer 0 |
| `BLLBridge.BLLModel.capacity_bound` | thm | (none) | Layer 0 |
| `BLLBridge.BLLModel.casesOn` | def | (none) | Layer 0 |
| `BLLBridge.BLLModel.ctorIdx` | def | (none) | Layer 0 |
| `BLLBridge.BLLModel.mk.inj` | thm | (none) | Layer 0 |
| `BLLBridge.BLLModel.mk.injEq` | thm | propext | Layer 0 |
| `BLLBridge.BLLModel.mk.noConfusion` | def | (none) | Layer 0 |
| `BLLBridge.BLLModel.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `BLLBridge.BLLModel.nVal` | def | (none) | Layer 0 |
| `BLLBridge.BLLModel.nVal_mono` | thm | (none) | Layer 0 |
| `BLLBridge.BLLModel.noConfusion` | def | (none) | Layer 0 |
| `BLLBridge.BLLModel.noConfusionType` | def | (none) | Layer 0 |
| `BLLBridge.BLLModel.recOn` | def | (none) | Layer 0 |
| `BLLBridge.BLLModel.toGradedBang` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime` | induct | (none) | Layer 0 |
| `BLLBridge.BLLRegime.bounded.elim` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime.bounded.inj` | thm | (none) | Layer 0 |
| `BLLBridge.BLLRegime.bounded.injEq` | thm | propext | Layer 0 |
| `BLLBridge.BLLRegime.bounded.noConfusion` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime.bounded.sizeOf_spec` | thm | (none) | Layer 0 |
| `BLLBridge.BLLRegime.casesOn` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime.ctorElim` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime.ctorElimType` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime.ctorIdx` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime.free.elim` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime.free.noConfusion` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime.free.sizeOf_spec` | thm | (none) | Layer 0 |
| `BLLBridge.BLLRegime.noConfusion` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime.noConfusionType` | def | (none) | Layer 0 |
| `BLLBridge.BLLRegime.recOn` | def | (none) | Layer 0 |
| `BLLBridge.GradedBang` | induct | (none) | Layer 0 |
| `BLLBridge.GradedBang.bangSize` | def | (none) | Layer 0 |
| `BLLBridge.GradedBang.bangSize_mono` | thm | (none) | Layer 0 |
| `BLLBridge.GradedBang.casesOn` | def | (none) | Layer 0 |
| `BLLBridge.GradedBang.ctorIdx` | def | (none) | Layer 0 |
| `BLLBridge.GradedBang.endCapacity` | def | (none) | Layer 0 |
| `BLLBridge.GradedBang.mk.inj` | thm | (none) | Layer 0 |
| `BLLBridge.GradedBang.mk.injEq` | thm | propext | Layer 0 |
| `BLLBridge.GradedBang.mk.noConfusion` | def | (none) | Layer 0 |
| `BLLBridge.GradedBang.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `BLLBridge.GradedBang.noConfusion` | def | (none) | Layer 0 |
| `BLLBridge.GradedBang.noConfusionType` | def | (none) | Layer 0 |
| `BLLBridge.GradedBang.recOn` | def | (none) | Layer 0 |
| `BLLBridge.HasGrowthGap` | def | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel` | induct | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.bangSize_poly` | thm | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.casesOn` | def | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.ctorIdx` | def | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.mk.inj` | thm | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.mk.injEq` | thm | propext | Layer 0 |
| `BLLBridge.PolyBLLModel.mk.noConfusion` | def | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.noConfusion` | def | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.noConfusionType` | def | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.poly_coeff` | def | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.poly_const` | def | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.recOn` | def | (none) | Layer 0 |
| `BLLBridge.PolyBLLModel.toBLLModel` | def | (none) | Layer 0 |
| `BLLBridge.bllEndCount` | def | (none) | Layer 0 |
| `BLLBridge.bll_filtration_bound` | thm | (none) | Layer 0 |
| `BLLBridge.bll_injection_bound_from_capacity` | thm | (none) | Layer 0 |
| `BLLBridge.both_regimes_inhabited` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.bounded_regime_has_deficit` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.contractionDeficit` | def | (none) | Layer 0 |
| `BLLBridge.contraction_cost_is_growth_gap` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.deficit_pos_of_bang_lt` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.deficit_zero_of_bang_ge` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.filtration_bound_mono` | thm | (none) | Layer 0 |
| `BLLBridge.freeBangModel` | def | (none) | Layer 0 |
| `BLLBridge.free_bang_full_capacity` | thm | (none) | Layer 0 |
| `BLLBridge.free_bang_no_capacity_gap` | thm | (none) | Layer 0 |
| `BLLBridge.free_regime_no_deficit` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.fullEndCount` | def | (none) | Layer 0 |
| `BLLBridge.linearBangModel` | def | Quot.sound, propext | Layer 0 |
| `BLLBridge.linear_bang_gap_at_1` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.linear_bang_lt_nVal_at_1` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.linear_deficit_pos` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.linear_lt_exponential` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.poly_bang_forces_gap` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.poly_bang_insufficient` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.poly_bll_capacity_gap` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.regime_decidable_at_grade` | thm | (none) | Layer 0 |
| `BLLBridge.regime_decidable_at_grade.match_1_1` | def | (none) | Layer 0 |
| `BLLBridge.unboundedBangModel` | def | Quot.sound, propext | Layer 0 |
| `BLLBridge.unbounded_bang_for_full_reflexivity` | thm | Quot.sound, propext | Layer 0 |
| `BLLBridge.unbounded_bang_for_full_reflexivity.match_1_1` | def | (none) | Layer 0 |
| `BLLBridge.unbounded_bang_no_gap` | thm | (none) | Layer 0 |
| `BLLBridge.unbounded_deficit_zero` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.CostCat` | induct | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.Hom` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.K_cur` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.K_unc` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.K_wL` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.assoc` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.casesOn` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.ccomp` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.cid` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.comp_id` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.cost` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.cost_comp` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.cost_cur` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.cost_id` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.cost_unc` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.cost_wL` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.ctorIdx` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.cur` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.cur_unc` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.id_comp` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.ihom` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.mk.noConfusion` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.noConfusion` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.noConfusionType` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.recOn` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.tensor` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.unc` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.unc_cur` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.unc_nat` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.wL` | def | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.wL_comp` | thm | (none) | Layer 0 |
| `ComplexityBoundary.CostCat.wL_id` | thm | (none) | Layer 0 |
| `ComplexityBoundary.ReflData` | induct | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.bwd` | def | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.bwd_fwd` | thm | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.casesOn` | def | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.ctorIdx` | def | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.fwd` | def | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.fwd_bwd` | thm | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.mk.inj` | thm | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.mk.injEq` | thm | propext | Layer 0 |
| `ComplexityBoundary.ReflData.mk.noConfusion` | def | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.noConfusion` | def | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.noConfusionType` | def | (none) | Layer 0 |
| `ComplexityBoundary.ReflData.recOn` | def | (none) | Layer 0 |
| `ComplexityBoundary.cost_fixed_point_lhs` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.cost_fixed_point_rhs` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.cost_iterate` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.cost_omega` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.cost_omega_compose` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.cost_omega_free_iso` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.cost_omega_id` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.cost_omega_with_iso_bound` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.cost_reflexiveCurry` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.cost_selfApp` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.cost_unc_id` | thm | Quot.sound, propext | Layer 0 |
| `ComplexityBoundary.iterate` | def | (none) | Layer 0 |
| `ComplexityBoundary.iterate.eq_1` | thm | (none) | Layer 0 |
| `ComplexityBoundary.iterate.eq_2` | thm | (none) | Layer 0 |
| `ComplexityBoundary.iterate.eq_def` | thm | (none) | Layer 0 |
| `ComplexityBoundary.iterate.match_1` | def | (none) | Layer 0 |
| `ComplexityBoundary.omega` | def | (none) | Layer 0 |
| `ComplexityBoundary.omega_fixed_point` | thm | (none) | Layer 0 |
| `ComplexityBoundary.reflexiveCurry` | def | (none) | Layer 0 |
| `ComplexityBoundary.selfApp` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate` | induct | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.adequate` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.casesOn` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.ctorIdx` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.encode` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.mk.inj` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.mk.injEq` | thm | propext | Layer 0 |
| `ComplexityReflexive.DepthAdequate.mk.noConfusion` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.noConfusion` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.noConfusionType` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.pair_data` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthAdequate.recOn` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthBounded` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat` | induct | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.Data` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.Hom` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.apply_` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.apply_comp` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.apply_id` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.assoc` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.casesOn` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.ccomp` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.cid` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.comp_id` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.ctorIdx` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.cur` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.cur_unc` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.depth_comp` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.depth_ext` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.depth_id` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.evalDepth` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.id_comp` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.ihom` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.mk.noConfusion` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.noConfusion` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.noConfusionType` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.recOn` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.tensor` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.unc` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.unc_cur` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.unc_nat` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.wL` | def | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.wL_comp` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthCat.wL_id` | thm | (none) | Layer 0 |
| `ComplexityReflexive.DepthHierarchyProper` | def | (none) | Layer 0 |
| `ComplexityReflexive.ReflData` | induct | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.bwd` | def | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.bwd_fwd` | thm | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.casesOn` | def | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.ctorIdx` | def | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.fwd` | def | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.fwd_bwd` | thm | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.mk.inj` | thm | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.mk.injEq` | thm | propext | Layer 0 |
| `ComplexityReflexive.ReflData.mk.noConfusion` | def | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.noConfusion` | def | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.noConfusionType` | def | (none) | Layer 0 |
| `ComplexityReflexive.ReflData.recOn` | def | (none) | Layer 0 |
| `ComplexityReflexive.SimulatesArbitraryDepth` | def | (none) | Layer 0 |
| `ComplexityReflexive.adequacy_forces_unbounded` | thm | (none) | Layer 0 |
| `ComplexityReflexive.bounded_contradicts_unbounded` | thm | (none) | Layer 0 |
| `ComplexityReflexive.depth_bound_propagation` | thm | (none) | Layer 0 |
| `ComplexityReflexive.depth_lhs_bounded` | thm | (none) | Layer 0 |
| `ComplexityReflexive.depthcat_satisfiable` | thm | (none) | Layer 0 |
| `ComplexityReflexive.fixed_point_depth_transfer` | thm | (none) | Layer 0 |
| `ComplexityReflexive.instDepthCatUnit` | def | (none) | Layer 0 |
| `ComplexityReflexive.no_bounded_universal_self_interpreter` | thm | (none) | Layer 0 |
| `ComplexityReflexive.no_uniform_bound` | thm | (none) | Layer 0 |
| `ComplexityReflexive.omega` | def | (none) | Layer 0 |
| `ComplexityReflexive.omega_fixed_point` | thm | (none) | Layer 0 |
| `ComplexityReflexive.reflexiveCurry` | def | (none) | Layer 0 |
| `ComplexityReflexive.reverse_roundtrip_zero_depth` | thm | (none) | Layer 0 |
| `ComplexityReflexive.roundtrip_zero_depth` | thm | (none) | Layer 0 |
| `ComplexityReflexive.selfApp` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem` | induct | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.casesOn` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.ctorIdx` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.diag_diverges` | thm | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.diag_halts` | thm | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.diag_prog` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.eval_det` | thm | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.eval_rel` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.halts` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.halts_def` | thm | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.mk.noConfusion` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.no` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.noConfusion` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.noConfusionType` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.pair` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.recOn` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.yes` | def | (none) | Layer 0 |
| `Conservativity.DecidabilitySystem.yes_ne_no` | thm | (none) | Layer 0 |
| `Conservativity.DiagonalSystem` | induct | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.Code` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.casesOn` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.ctorIdx` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.diag` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.diag_spec` | thm | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.goedel` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.instantiate` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.mk.noConfusion` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.noConfusion` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.noConfusionType` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.recOn` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.sub` | def | (none) | Layer 0 |
| `Conservativity.DiagonalSystem.sub_spec` | thm | (none) | Layer 0 |
| `Conservativity.NamingSystem` | induct | (none) | Layer 0 |
| `Conservativity.NamingSystem.casesOn` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.ctorIdx` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.diag_closure` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.diag_closure_spec` | thm | (none) | Layer 0 |
| `Conservativity.NamingSystem.eval_det` | thm | (none) | Layer 0 |
| `Conservativity.NamingSystem.eval_rel` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.fst` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.mk.noConfusion` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.noConfusion` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.noConfusionType` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.pair` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.pair_fst` | thm | (none) | Layer 0 |
| `Conservativity.NamingSystem.pair_snd` | thm | (none) | Layer 0 |
| `Conservativity.NamingSystem.recOn` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.smn` | def | (none) | Layer 0 |
| `Conservativity.NamingSystem.smn_spec` | thm | (none) | Layer 0 |
| `Conservativity.NamingSystem.snd` | def | (none) | Layer 0 |
| `Conservativity.ReflCat` | induct | (none) | Layer 0 |
| `Conservativity.ReflCat.Hom` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.assoc` | thm | (none) | Layer 0 |
| `Conservativity.ReflCat.casesOn` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.ccomp` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.cid` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.comp_id` | thm | (none) | Layer 0 |
| `Conservativity.ReflCat.ctorIdx` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.cur` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.cur_unc` | thm | (none) | Layer 0 |
| `Conservativity.ReflCat.id_comp` | thm | (none) | Layer 0 |
| `Conservativity.ReflCat.ihom` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.mk.noConfusion` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.noConfusion` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.noConfusionType` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.recOn` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.tensor` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.unc` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.unc_cur` | thm | (none) | Layer 0 |
| `Conservativity.ReflCat.unc_nat` | thm | (none) | Layer 0 |
| `Conservativity.ReflCat.wL` | def | (none) | Layer 0 |
| `Conservativity.ReflCat.wL_comp` | thm | (none) | Layer 0 |
| `Conservativity.ReflCat.wL_id` | thm | (none) | Layer 0 |
| `Conservativity.all_systems_satisfiable` | thm | (none) | Layer 0 |
| `Conservativity.constructive_witness` | thm | (none) | Layer 0 |
| `Conservativity.instDecidabilitySystemBool` | def | (none) | Layer 0 |
| `Conservativity.instDecidabilitySystemBool.match_1` | def | (none) | Layer 0 |
| `Conservativity.instDiagonalSystemUnit` | def | (none) | Layer 0 |
| `Conservativity.instNamingSystemUnit` | def | (none) | Layer 0 |
| `Conservativity.instNamingSystemUnit.match_1` | def | (none) | Layer 0 |
| `Conservativity.instReflCatUnit` | def | (none) | Layer 0 |
| `Constructed` | induct | (none) | Layer 0 |
| `Constructed.casesOn` | def | (none) | Layer 0 |
| `Constructed.recOn` | def | (none) | Layer 0 |
| `Constructed.witness` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.BarrierLandscape` | induct | (none) | Layer 0 |
| `ConstructiveBarriers.BarrierLandscape.bgs_barrier` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.BarrierLandscape.casesOn` | def | (none) | Layer 0 |
| `ConstructiveBarriers.BarrierLandscape.non_locality` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.BarrierLandscape.recOn` | def | (none) | Layer 0 |
| `ConstructiveBarriers.BarrierLandscape.relativization` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle` | induct | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.casesOn` | def | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.collapse` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.ctorIdx` | def | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.mk.inj` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.mk.injEq` | thm | propext | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.mk.noConfusion` | def | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.noConfusion` | def | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.noConfusionType` | def | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.oracle` | def | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.poly_degree` | def | (none) | Layer 0 |
| `ConstructiveBarriers.CollapseOracle.recOn` | def | (none) | Layer 0 |
| `ConstructiveBarriers.HasGrowthGap` | def | (none) | Layer 0 |
| `ConstructiveBarriers.Oracle` | def | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel` | induct | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.casesOn` | def | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.ctorIdx` | def | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.mk.inj` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.mk.injEq` | thm | propext | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.mk.noConfusion` | def | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.nProg` | def | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.nVal` | def | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.noConfusion` | def | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.noConfusionType` | def | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.oracle` | def | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.recOn` | def | (none) | Layer 0 |
| `ConstructiveBarriers.OracleAugmentedModel.swapOracle` | def | (none) | Layer 0 |
| `ConstructiveBarriers.PolyBounded` | def | (none) | Layer 0 |
| `ConstructiveBarriers.RelativizingProp` | def | (none) | Layer 0 |
| `ConstructiveBarriers.TTProperty` | def | (none) | Layer 0 |
| `ConstructiveBarriers.barrierLandscapeWitness` | def | Quot.sound, propext | Layer 0 |
| `ConstructiveBarriers.conservativity` | thm | propext | Layer 0 |
| `ConstructiveBarriers.emptyOracle` | def | (none) | Layer 0 |
| `ConstructiveBarriers.gap_achievable` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.gap_can_fail` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.gap_can_fail.match_1_1` | def | (none) | Layer 0 |
| `ConstructiveBarriers.growth_gap_compatible_with_collapse` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.growth_gap_independent_of_tt` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.growth_gap_independent_of_tt.match_1_1` | def | (none) | Layer 0 |
| `ConstructiveBarriers.growth_gap_model_oracle_biconditional` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.growth_gap_not_tt_uniform` | thm | Quot.sound, propext | Layer 0 |
| `ConstructiveBarriers.growth_gap_not_tt_uniform.match_1_6` | def | (none) | Layer 0 |
| `ConstructiveBarriers.growth_gap_oracle_biconditional` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.growth_gap_tt_type_mismatch` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.growth_gap_tt_type_mismatch.match_1_1` | def | (none) | Layer 0 |
| `ConstructiveBarriers.hasTrueOutput` | def | (none) | Layer 0 |
| `ConstructiveBarriers.hasTrueOutput_satisfiable` | thm | propext | Layer 0 |
| `ConstructiveBarriers.no_growth_gap_oracle_biconditional` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.oracle_irrelevance` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.relativizing_cannot_separate` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.relativizing_sep_no_collapse` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.syntactic_invariant_orthogonal_to_separation` | thm | (none) | Layer 0 |
| `ConstructiveBarriers.trivialCollapseOracle` | def | (none) | Layer 0 |
| `ConstructiveBarriers.variable_disjointness` | thm | Quot.sound, propext | Layer 0 |
| `ConstructiveBarriers.variable_disjointness.match_1_6` | def | (none) | Layer 0 |
| `Diaconescu.GlobalChoice` | induct | (none) | Layer 0 |
| `Diaconescu.GlobalChoice.casesOn` | def | (none) | Layer 0 |
| `Diaconescu.GlobalChoice.choose_bool` | def | (none) | Layer 0 |
| `Diaconescu.GlobalChoice.choose_spec` | thm | (none) | Layer 0 |
| `Diaconescu.GlobalChoice.ctorIdx` | def | (none) | Layer 0 |
| `Diaconescu.GlobalChoice.mk.noConfusion` | def | (none) | Layer 0 |
| `Diaconescu.GlobalChoice.noConfusion` | def | (none) | Layer 0 |
| `Diaconescu.GlobalChoice.noConfusionType` | def | (none) | Layer 0 |
| `Diaconescu.GlobalChoice.recOn` | def | (none) | Layer 0 |
| `Diaconescu.b_eq_implies_p` | thm | (none) | Layer 0 |
| `Diaconescu.b_ne_implies_not_p` | thm | Quot.sound, propext | Layer 0 |
| `Diaconescu.b₁` | def | (none) | Layer 0 |
| `Diaconescu.b₁_spec` | thm | (none) | Layer 0 |
| `Diaconescu.b₂` | def | (none) | Layer 0 |
| `Diaconescu.b₂_spec` | thm | (none) | Layer 0 |
| `Diaconescu.diaconescu` | thm | Quot.sound, propext | Layer 0 |
| `Diaconescu.p_implies_pred_eq` | thm | Quot.sound, propext | Layer 0 |
| `Diaconescu.pred_U` | def | (none) | Layer 0 |
| `Diaconescu.pred_U_nonempty` | thm | (none) | Layer 0 |
| `Diaconescu.pred_V` | def | (none) | Layer 0 |
| `Diaconescu.pred_V_nonempty` | thm | (none) | Layer 0 |
| `Diaconescu.pred_eq_implies_b_eq` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate` | induct | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.adequate` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.casesOn` | def | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.ctorIdx` | def | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.encode` | def | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.mk.inj` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.mk.injEq` | thm | propext | Layer 0 |
| `EpiReflexive.DepthAdequate.mk.noConfusion` | def | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.noConfusion` | def | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.noConfusionType` | def | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.pair_data` | def | (none) | Layer 0 |
| `EpiReflexive.DepthAdequate.recOn` | def | (none) | Layer 0 |
| `EpiReflexive.DepthBounded` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat` | induct | (none) | Layer 0 |
| `EpiReflexive.DepthCat.Data` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.Hom` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.apply_` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.apply_comp` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.apply_id` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.assoc` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.casesOn` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.ccomp` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.cid` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.comp_id` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.ctorIdx` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.cur` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.cur_unc` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.depth_comp` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.depth_ext` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.depth_id` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.evalDepth` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.id_comp` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.ihom` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.mk.noConfusion` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.noConfusion` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.noConfusionType` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.recOn` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.tensor` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.unc` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.unc_cur` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.unc_nat` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.wL` | def | (none) | Layer 0 |
| `EpiReflexive.DepthCat.wL_comp` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthCat.wL_id` | thm | (none) | Layer 0 |
| `EpiReflexive.DepthFaithful` | def | (none) | Layer 0 |
| `EpiReflexive.DepthHierarchyProper` | def | (none) | Layer 0 |
| `EpiReflexive.EndBounded` | def | (none) | Layer 0 |
| `EpiReflexive.ReflData` | induct | (none) | Layer 0 |
| `EpiReflexive.ReflData.bwd` | def | (none) | Layer 0 |
| `EpiReflexive.ReflData.bwd_fwd` | thm | (none) | Layer 0 |
| `EpiReflexive.ReflData.casesOn` | def | (none) | Layer 0 |
| `EpiReflexive.ReflData.ctorIdx` | def | (none) | Layer 0 |
| `EpiReflexive.ReflData.fwd` | def | (none) | Layer 0 |
| `EpiReflexive.ReflData.fwd_bwd` | thm | (none) | Layer 0 |
| `EpiReflexive.ReflData.mk.inj` | thm | (none) | Layer 0 |
| `EpiReflexive.ReflData.mk.injEq` | thm | propext | Layer 0 |
| `EpiReflexive.ReflData.mk.noConfusion` | def | (none) | Layer 0 |
| `EpiReflexive.ReflData.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `EpiReflexive.ReflData.noConfusion` | def | (none) | Layer 0 |
| `EpiReflexive.ReflData.noConfusionType` | def | (none) | Layer 0 |
| `EpiReflexive.ReflData.recOn` | def | (none) | Layer 0 |
| `EpiReflexive.SelfAppDataSurjective` | def | (none) | Layer 0 |
| `EpiReflexive.SelfAppEndoCancel` | def | (none) | Layer 0 |
| `EpiReflexive.SelfAppEpi` | def | (none) | Layer 0 |
| `EpiReflexive.adequate_implies_faithful` | thm | (none) | Layer 0 |
| `EpiReflexive.cur_injective` | thm | (none) | Layer 0 |
| `EpiReflexive.data_surj_comp_surjective` | thm | (none) | Layer 0 |
| `EpiReflexive.endBounded_closed_comp` | thm | (none) | Layer 0 |
| `EpiReflexive.endBounded_contains_id` | thm | (none) | Layer 0 |
| `EpiReflexive.endBounded_monotone` | thm | (none) | Layer 0 |
| `EpiReflexive.endBounded_monotone'` | thm | (none) | Layer 0 |
| `EpiReflexive.epi_bounded_satisfiable` | thm | (none) | Layer 0 |
| `EpiReflexive.epi_implies_endo_cancel` | thm | (none) | Layer 0 |
| `EpiReflexive.faithful_bounded_hierarchy_impossible` | thm | (none) | Layer 0 |
| `EpiReflexive.filtration_omega_compatible` | thm | (none) | Layer 0 |
| `EpiReflexive.fixed_point_depth_transfer` | thm | (none) | Layer 0 |
| `EpiReflexive.fwd_mono` | thm | (none) | Layer 0 |
| `EpiReflexive.gap_orthogonality` | thm | (none) | Layer 0 |
| `EpiReflexive.instDepthCatUnit` | def | (none) | Layer 0 |
| `EpiReflexive.omega` | def | (none) | Layer 0 |
| `EpiReflexive.omega_depth_bound` | thm | (none) | Layer 0 |
| `EpiReflexive.omega_eq_implies_post_selfApp_eq` | thm | (none) | Layer 0 |
| `EpiReflexive.omega_fixed_point` | thm | (none) | Layer 0 |
| `EpiReflexive.omega_injective_bounded` | thm | (none) | Layer 0 |
| `EpiReflexive.omega_injective_iff_endo_cancel` | thm | (none) | Layer 0 |
| `EpiReflexive.omega_injective_of_epi` | thm | (none) | Layer 0 |
| `EpiReflexive.omega_lhs_depth_bound` | thm | (none) | Layer 0 |
| `EpiReflexive.pairwise_consistency` | thm | (none) | Layer 0 |
| `EpiReflexive.reflexiveCurry` | def | (none) | Layer 0 |
| `EpiReflexive.selfApp` | def | (none) | Layer 0 |
| `EpiReflexive.selfApp_comp_depth_bound` | thm | (none) | Layer 0 |
| `EpiReflexive.trivial_depth_bounded` | thm | (none) | Layer 0 |
| `EpiReflexive.trivial_hierarchy_not_proper` | thm | (none) | Layer 0 |
| `EpiReflexive.trivial_selfApp_epi` | thm | (none) | Layer 0 |
| `EpiReflexive.unc_injective` | thm | (none) | Layer 0 |
| `EpiReflexive.upper_bound_transfer` | thm | (none) | Layer 0 |
| `FixedPoint.Accessibility.exists_uniform_cardinal_presentable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Accessibility.exists_uniform_presentable_left_adjoint` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Accessibility.ihom_isAccessible` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Accessibility.ihom_isAccessible.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Accessibility.ihom_preservesColimit_nat_diagram` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Accessibility.ihom_preservesColimitsOfShape_nat` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Accessibility.isCardinalAccessible_coyoneda_comp_rightAdj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Accessibility.isCardinalAccessible_of_coyoneda_comp_accessible` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Accessibility.rightAdjoint_isAccessible` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Accessibility.rightAdjoint_isCardinalAccessible` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.Equiv` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.HasSelfReference` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.Prog` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.Representable` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.Universal` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.compTranslate` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.compTranslate_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.compTranslate_ext` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.denumerable` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.eval` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.evalCode` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.evalCode_pair` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.evalCode_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.eval_partrec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.fromCode` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.fromCode_ext` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.hasSelfReference_of_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.injTranslate` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.injTranslate_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.injTranslate_ext` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.injTranslate_injective` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.pad` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.pad_avoids_finset` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.pad_eval` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.pad_injective` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.projEvalCode` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.projEvalCode_pair` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.projProg` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.projProg_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.representable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.representable_of` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.smn` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.smn_fun` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.smn_fun_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.smn_fun_injective` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.smn_fun_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.toCode` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.toCode_ext` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.translate` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.translate.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.translate_ext` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.universal` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.universalProg` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.universalProg_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.CompModel.universal_of` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.backward_ext` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.equiv` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.forward_ext` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.symm` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.toEquiv` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.toWeak` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ComputableIso.trans` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.HasModulationClass` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.HasModulationClass.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.HasModulationClass.eq_2` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.HasModulationClass.eq_3` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.HasModulationClass.eq_4` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.HasModulationClass.match_1` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass` | induct | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.ctorElim` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.ctorElimType` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.ctorIdx` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.decidable.elim` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.decidable.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.noConfusionType` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.opaque.elim` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.opaque.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.recOn` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.refuteOnly.elim` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.refuteOnly.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.toCtorIdx` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.verifyOnly.elim` | def | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationClass.verifyOnly.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.ChurchTuring.ModulationVerifiable` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.Cert` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.complete` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.computable_verify` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.denumerable` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.sound` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.ModulationVerifiable.verify` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.invFun` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.invFun_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.invFun_ext` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.toEquiv` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.toFun` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.toFun_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.WeakComputableIso.toFun_ext` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.characterization` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.codeModel` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.codeModel_HasSelfReference_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.codeModel_eval_partrec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.codeModel_hasSelfReference` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.codeModel_iso_self` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.computableIso_refl` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.decidable_iff_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.effective_myhill` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.equiv_refl` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.equiv_symm` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.equiv_symm.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.equiv_symm.match_1_3` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.equiv_trans` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.evaluation_is_verification_and_refutation` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.modulationClass_exists` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.modulationClass_unique` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.modulation_evaluation_separation` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.modulation_reversible` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.refuteOnly_inhabited` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.rice_separation` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.rice_separation.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.rice_separation.match_1_3` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.rogers_isomorphism` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.rogers_weak` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.undecidable_localized` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.verification_refutation_separation` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ChurchTuring.verifyOnly_inhabited` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ComputationallyUniversal` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.dimension_stable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.omega` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.omega_fixed_point` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.reflexive` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.reflexive_eq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.selfApp` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.ConvergencePipeline.spec` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionIncrement` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionIncrement.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionIncrement.increments` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionIncrement.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.dim_equiv` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.embedded_stable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.lambek` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.DimensionalDissolution.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.FinSetDimensional.finset_cardinality_diverges` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.FinSetDimensional.finset_cardinality_strictly_increasing` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.FinSetDimensional.finset_iterateCard_injective` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.FinSetDimensional.finset_iterateCard_strictMono` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.FinSetDimensional.iterateCard` | def | propext | Layer 0 |
| `FixedPoint.Dimension.FinSetDimensional.iterateCard.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.FinSetDimensional.iterateCard_ge_two` | thm | Quot.sound, propext | Layer 0 |
| `FixedPoint.Dimension.FinSetDimensional.iterateCard_succ` | thm | propext | Layer 0 |
| `FixedPoint.Dimension.FinSetDimensional.iterateCard_zero` | thm | propext | Layer 0 |
| `FixedPoint.Dimension.HasDimension` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.HasDimension.congr_simp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.HasEmbeddedDimension` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.HasUniqueDimension` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.IsThin` | induct | (none) | Layer 0 |
| `FixedPoint.Dimension.IsThin.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.IsThin.eq_of_hom` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.IsThin.recOn` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.MethodResultConvergence` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.absorbs` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.dim_constant` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.dim_stable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.lambek` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.MethodResultConvergence.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.TruncationLevel` | induct | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.below` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.brecOn` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.brecOn.eq` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.brecOn.go` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.chainDimension` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.chainDimension.eq_1` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.chainDimension.eq_2` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.chainDimension.eq_def` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.chainDimension.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.chainDimension_injective` | thm | propext | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.chainDimension_injective.match_1_4` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.chainDimension_injective.match_1_6` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.chainDimension_succ` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.chainDimension_zero` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.ctorElim` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.ctorElimType` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.ctorIdx` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.dimOmega.elim` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.dimOmega.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.dimSucc.elim` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.dimSucc.inj` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.dimSucc.injEq` | thm | propext | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.dimSucc.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.dimSucc.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.dimZero.elim` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.dimZero.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.noConfusionType` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.TruncationLevel.recOn` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.adamekGeneratedChain` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.adamekGeneratedChain.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.adamekIdentityMorphism` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.categorical_lindstrom` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.categorical_lindstrom.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.categorical_lindstrom.match_1_3` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.chain_dimension_injective_ne` | thm | propext | Layer 0 |
| `FixedPoint.Dimension.chain_dimension_ne_succ` | thm | propext | Layer 0 |
| `FixedPoint.Dimension.chain_is_graded` | thm | propext | Layer 0 |
| `FixedPoint.Dimension.colimit_no_finite_dimension` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.computationally_universal_of_tensor` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.computationally_universal_of_tensor.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.convergencePipeline` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.convergence_carrier_eq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.convergence_gives_reflexive` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.dimensionIncrement_graded` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.dimensionIncrement_has_all_higher_dims` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.dimensionIncrement_no_finite_dim_at_fixedpoint` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.dimension_eventually_constant_at_fixedpoint` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.dimension_iso_invariant` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.dimension_unique_at_index` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.dimensionalDissolution` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.fixedpoint_absorbs_increment` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.fixedpoint_dimension_dichotomy` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.fixedpoint_dimension_iff` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.fixedpoint_dimension_stable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.fixedpoint_dimension_stable_inv` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.fixedpoint_has_all_higher_dims` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.fixedpoint_has_all_higher_dims.match_1_1` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.fixedpoint_has_succ_dim` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.fixedpoint_implies_chain_stabilized` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.fixedpoint_no_finite_dimension` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.functor_increments_dimension` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.functor_increments_twice` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.functor_maps_dimSucc` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.functor_succ_dimension` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.functor_zero_to_one` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.generatedChain_dimension_stable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.generatedChain_hasDimension` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.generatedChain_strict_grading` | thm | propext | Layer 0 |
| `FixedPoint.Dimension.graded_filtration` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.initial_has_dimZero` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.instDecidableEqTruncationLevel` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.instDecidableEqTruncationLevel.decEq` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.instDecidableEqTruncationLevel.decEq.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.instDimensionIncrement` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.instReprTruncationLevel` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.instReprTruncationLevel.repr` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.instReprTruncationLevel.repr.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.iterateFunctor` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.iterateFunctor.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.iterateFunctor_iso_at_fixedpoint` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.iterate_functor_dimension` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.iterate_has_dimension` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.method_result_convergence` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.no_finite_dimension_at_fixedpoint` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.no_initial_algebra_no_pipeline` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.no_initial_algebra_no_pipeline.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.no_spec_no_reflexive` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.no_spec_no_reflexive.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.spec_dimension_iff` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.spec_dimension_stable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.spec_dissolution` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.spec_method_result_convergence` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.spec_no_finite_dimension` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.spec_yoneda_ihom_iso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.thin_eq` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.thin_hom_card_le_one` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.thin_hom_subsingleton` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.thin_iso_unique` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.thin_no_nontrivial_computation` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.thin_no_two_distinct` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.thin_no_two_distinct.match_1_1` | def | (none) | Layer 0 |
| `FixedPoint.Dimension.thin_reflexive_trivial` | thm | (none) | Layer 0 |
| `FixedPoint.Dimension.yoneda_dimension_iff` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.yoneda_fixedpoint_dimension_stable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.yoneda_ihom_iso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.yoneda_ihom_obj_iso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.yoneda_preserves_dimension` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.yoneda_preserves_iso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.yoneda_reflects_dimension` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Dimension.yoneda_reflects_iso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FinSet.card_hom_gt` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FinSet.card_self_hom_gt` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FinSet.no_finite_fixed_point` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FinSet.pow_gt_base` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FinSet.self_pow_gt` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.algebra` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.carrier` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.fixedPointIso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.isInitial` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.FixedPointSpec.strIso` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.IHomAlgebra` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekAlgebra` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekAlgebraHom` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekAlgebraHom_unique` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekAlgebra_a` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekAlgebra_str` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekBaseIso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekColimit` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekColimit_isInitialAlgebra` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekFixedPoint` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekFromInitial` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekFromInitial_isInitial` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekIsInitial` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekIterationFunctor` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekStr` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekStr.congr_simp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekStr_fac` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekStructureIso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamekSuccStruct` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamek_induction` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamek_induction_unique` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamek_rec` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamek_rec_fac` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.adamek_rec_unique` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.algebraCocone` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.algebraCoconeApp` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.algebraCoconeApp.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Iteration.algebraCoconeApp_succ` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.algebraCoconeApp_zero` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.algebraCocone_app` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.extendCocone` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.extendCocone.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Iteration.extendCocone.match_4` | def | (none) | Layer 0 |
| `FixedPoint.Iteration.initialChain` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.initialChain_map_succ` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.initialChain_map_succ_eq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.initialChain_obj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.iterateMap` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.iterateMap_comp_algebraCoconeApp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.iterateObj` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.iterateObj.congr_simp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.iterateObj.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.iterateObj.eq_2` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.iterateObj.eq_def` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.iterateObj.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Iteration.preservedColimit` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.shiftCocone` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.shiftCoconeIsColimit` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.shiftCoconeIsColimit.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Iteration.shiftCocone_ι_app` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.standardCocone` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Iteration.standardIsColimit` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.AbstractFixedPointProperty` | induct | (none) | Layer 0 |
| `FixedPoint.Reflexive.AbstractFixedPointProperty.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.AbstractFixedPointProperty.fixed_point` | thm | (none) | Layer 0 |
| `FixedPoint.Reflexive.AbstractFixedPointProperty.recOn` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.ClosedContainer` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.boundary` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.carrier` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.eval` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.eval_name` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.name` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.name_eval` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.omega` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.omega_fixed_point` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.selfReference` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ClosedContainer.selfReference_eq_omega_id` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.Prog` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.denumerable` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.eval` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.eval_partrec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.representable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.s` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.s_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.s_injective` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.s_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ComputabilityStructure.universal` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.FixedPointBridge` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.FixedPointBridge.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.FixedPointBridge.fromReflexive` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.FixedPointBridge.omega_endo` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.FixedPointBridge.omega_fp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.FixedPointBridge.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.IdentityLoop` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.IdentityLoop.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.IdentityLoop.computation_from_identity` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.IdentityLoop.eval_is_unfold` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.IdentityLoop.fold_unfold_id` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.IdentityLoop.quine` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.IdentityLoop.quine_is_fold` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.IdentityLoop.quine_self_recognition` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.IdentityLoop.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.IdentityLoop.unfold_fold_eval` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.kleene` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.model` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.KleeneDerivation.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.LambdaModel` | induct | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.abs` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.app` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.carrier` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.ctorIdx` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.mk.inj` | thm | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.mk.injEq` | thm | propext | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.mk.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.noConfusionType` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.omegaMap` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.omegaMap.eq_1` | thm | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.omegaMap_eq` | thm | propext | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.recOn` | def | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.β_law` | thm | (none) | Layer 0 |
| `FixedPoint.Reflexive.LambdaModel.η_law` | thm | (none) | Layer 0 |
| `FixedPoint.Reflexive.ProgEquiv` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.carrier` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.curryEquiv` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.fromSpec` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.fromSpec_carrier` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.fromSpec_iso` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.identityLoop` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.iso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.omega` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.omega.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.omegaSq` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.omegaSq.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.omega_comp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.omega_comp_iso_inv` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.omega_eq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.omega_fixed_point` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.omega_id` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveCurry` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveCurry.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveCurry_reflexiveUncurry` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveUncurry` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveUncurry.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveUncurry_eq_whiskerLeft_selfApp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveUncurry_omega` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveUncurry_omegaSq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveUncurry_omegaSq_eq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveUncurry_omegaSq_id` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.reflexiveUncurry_reflexiveCurry` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.selfApp` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.selfApp.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.selfApp_eq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.selfApp_eq_reflexiveUncurry_id` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.selfApp_eq_uncurry` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.spec` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.toClosedContainer` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.toClosedContainer_omega` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.toLambdaModel` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.toLambdaModel_fixedPoint` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.whiskerLeft_comp_selfApp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.ReflexiveObject.whiskerLeft_iso_hom_selfApp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.eval_recovers` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.evaluator` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.fixed_point` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.naming` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.SelfIndexedComputation.refl` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.categorical_implies_kleene` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.compModelFromReflexive` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.fixed_point_parallel` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.full_kleene_bridge` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.global_section_naming` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.kleeneDerivation` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.kleene_gives_afpp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.naming_equiv` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.naming_representable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.naming_surjective` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.omega_is_morphism_fixed_point` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.selfApp_is_uncurry_id` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.selfApp_recovers_named` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.selfIndexedAFPP` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.selfIndexedComputation` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Reflexive.self_indexed_kleene` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Separation.convergence_gives_container` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Separation.convergence_gives_identity_loop` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Separation.no_convergence_no_self_reference` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Separation.self_contained_incompleteness` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Stratification.conditional_existence_above_convergence` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Stratification.conditional_existence_above_convergence.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Stratification.full_stratification` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Stratification.identity_loop_unconditional` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Stratification.incompleteness_is_identity_modulation` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Stratification.mode_gap_intrinsic_to_naming` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Stratification.nominal_self_reference_conditional` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Stratification.self_reference_stratification` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Stratification.structural_derives_from_identity` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Stratification.structural_self_reference_total` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.SubstrateCategory` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.SubstrateCategory.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.SubstrateCategory.closed` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.SubstrateCategory.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.SubstrateCategory.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.SubstrateCategory.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.SubstrateCategory.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.SubstrateCategory.presentable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.SubstrateCategory.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tensor.LawvereTheory` | induct | (none) | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.allTotal` | thm | (none) | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.ctorIdx` | def | (none) | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.mk.inj` | thm | (none) | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.mk.injEq` | thm | propext | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.mk.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.noConfusionType` | def | (none) | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.recOn` | def | (none) | Layer 0 |
| `FixedPoint.Tensor.LawvereTheory.toEAT` | def | (none) | Layer 0 |
| `FixedPoint.Tensor.bvTensorLawvere` | def | (none) | Layer 0 |
| `FixedPoint.Tensor.claimA'_lawvereLinton_extends` | thm | (none) | Layer 0 |
| `FixedPoint.Tensor.claimA_bvTensor_extends` | thm | (none) | Layer 0 |
| `FixedPoint.TensorLeftFinitelyPresentable` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.TensorLeftFinitelyPresentable.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.TensorLeftFinitelyPresentable.preserves` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.TensorLeftFinitelyPresentable.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Theories.DomainCondition` | induct | (none) | Layer 0 |
| `FixedPoint.Theories.DomainCondition.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.Theories.DomainCondition.ctorIdx` | def | (none) | Layer 0 |
| `FixedPoint.Theories.DomainCondition.description` | def | (none) | Layer 0 |
| `FixedPoint.Theories.DomainCondition.mk.inj` | thm | (none) | Layer 0 |
| `FixedPoint.Theories.DomainCondition.mk.injEq` | thm | propext | Layer 0 |
| `FixedPoint.Theories.DomainCondition.mk.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Theories.DomainCondition.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.Theories.DomainCondition.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Theories.DomainCondition.noConfusionType` | def | (none) | Layer 0 |
| `FixedPoint.Theories.DomainCondition.operation` | def | (none) | Layer 0 |
| `FixedPoint.Theories.DomainCondition.recOn` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation` | induct | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.arity` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.ctorIdx` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.isTotal` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.mk.inj` | thm | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.mk.injEq` | thm | propext | Layer 0 |
| `FixedPoint.Theories.EATOperation.mk.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.name` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.noConfusionType` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.recOn` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATOperation.target` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATSort` | induct | (none) | Layer 0 |
| `FixedPoint.Theories.EATSort.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATSort.ctorIdx` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATSort.mk.inj` | thm | (none) | Layer 0 |
| `FixedPoint.Theories.EATSort.mk.injEq` | thm | propext | Layer 0 |
| `FixedPoint.Theories.EATSort.mk.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATSort.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.Theories.EATSort.name` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATSort.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATSort.noConfusionType` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATSort.recOn` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory` | induct | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.conditions` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.ctorIdx` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.isAlgebraic` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.mk.inj` | thm | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.mk.injEq` | thm | propext | Layer 0 |
| `FixedPoint.Theories.EATheory.mk.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.noConfusionType` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.operations` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.recOn` | def | (none) | Layer 0 |
| `FixedPoint.Theories.EATheory.sorts` | def | (none) | Layer 0 |
| `FixedPoint.Theories.instDecidableEqEATSort` | def | (none) | Layer 0 |
| `FixedPoint.Theories.instDecidableEqEATSort.decEq` | def | (none) | Layer 0 |
| `FixedPoint.Theories.instDecidableEqEATSort.decEq.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Theories.instReprDomainCondition` | def | propext | Layer 0 |
| `FixedPoint.Theories.instReprDomainCondition.repr` | def | propext | Layer 0 |
| `FixedPoint.Theories.instReprEATOperation` | def | propext | Layer 0 |
| `FixedPoint.Theories.instReprEATOperation.repr` | def | propext | Layer 0 |
| `FixedPoint.Theories.instReprEATSort` | def | propext | Layer 0 |
| `FixedPoint.Theories.instReprEATSort.repr` | def | propext | Layer 0 |
| `FixedPoint.Theories.instReprEATheory` | def | propext | Layer 0 |
| `FixedPoint.Theories.instReprEATheory.repr` | def | propext | Layer 0 |
| `FixedPoint.Tower.GeneratedChain` | induct | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.casesOn` | def | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.chain` | def | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.ctorIdx` | def | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.generated` | def | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.mk.inj` | thm | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.mk.injEq` | thm | propext | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.mk.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.noConfusion` | def | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.noConfusionType` | def | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChain.recOn` | def | (none) | Layer 0 |
| `FixedPoint.Tower.GeneratedChainMorphism` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.m_compatible` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.mk.congr_simp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.morph` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.GeneratedChainMorphism.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.OmegaChain` | def | (none) | Layer 0 |
| `FixedPoint.Tower.TowerIso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.TowerMorphism` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.adamekChainMorphismComponents` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.adamekChainMorphismComponents.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.adamekChainMorphismComponents.eq_2` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.adamekChainMorphismComponents.eq_def` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.adamekChainMorphismComponents.match_1` | def | (none) | Layer 0 |
| `FixedPoint.Tower.adamekChainMorphismTo_unique` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.adamekChainMorphism_ext` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.adamekChain_initial` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.adamekSpec` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.adamekToSpec` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.carrierToColimit` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.carrierToColimit_colimitToCarrier` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.colimitToCarrier` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.colimitToCarrier_carrierToColimit` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.collapseEndoOfIHom` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.collapseEndoOfIHom_eq_id` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.collapseIso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.collapseIsoOfIHom` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.collapseIsoOfIHom_hom_eq_id` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.collapseMap` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.collapseMap_comm` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.collapseMap_unique` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.generatedChainOfIHom` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.generatedChainOfIHom.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.identityChainMorphism` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.identityChainMorphism.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.sharedCollapseEndo` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.sharedCollapseEndo.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.sharedCollapseEndo_comm` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.towerColimitIso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.towerColimitMap` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.twoSpecChainMorphism` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.twoSpecCollapse` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.twoSpecCollapseIso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.twoSpecCollapse_is_unique` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Tower.twoSpecGeneratedChains` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.carrier` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.cocone` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.forced` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.genChain` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.isColimit` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.lambek` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.reflexiveObject` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.selfIdentity` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Triforce.selfIndexed` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.eval` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.eval_compat` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.eval_id` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.CoherentSelfIndexedFixedPoint.toSelfIndexedFixedPoint` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.algebraStr` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.carrier` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.isInitial` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.lambekIso` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.HasAdamekFixedPoint.strIsIso` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.isoAt` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.naturality` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.PresentableAgreement.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint` | induct | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.adamek` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.casesOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.ctorIdx` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.mk.inj` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.mk.injEq` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.mk.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.mk.sizeOf_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.noConfusion` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.noConfusionType` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.recOn` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.SelfIndexedFixedPoint.selfIndexing` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.bv_endofunctor_unique` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.bv_uniqueness_pipeline` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.closedAdjunction` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.coherentFromReflexive` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.densityPropagation` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.densityPropagation_ihom` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.density_approach_reduces_conjecture` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.endofunctorUnique` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.endofunctor_forced_by_bv_structure` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.eval_id_from_compat` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.hasAdamekFixedPoint_of_spec` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.hasAdamekFixedPoint_of_standard` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.ihom_hasAdamekFixedPoint` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.ihom_selfIndexedFixedPoint` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.monoidal_structure_forces_ihom` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.reflexiveEval` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.rightAdjointForcedToIHom` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.right_adjoint_of_tensor_is_ihom` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.selfIndexingEquiv` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.self_indexed_terminal_conjecture` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.terminal_characterization_from_adjunction` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.Uniqueness.unit_coherence` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.adamekTriforce` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.adamekTriforce_carrier` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.fixedPoint_exists` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.fixedPoint_unique` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ihom_preservesColimit_of_tensor` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.ihom_preservesColimitsOfShape_nat_of_tensor` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.instHasColimitsOfSize_fixedPoint` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `FixedPoint.iterationFromInitial` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `GradedNonUniformity.GradeStructure` | induct | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.N_End` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.N_End_mono` | thm | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.N_L` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.N_L_mono` | thm | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.casesOn` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.ctorIdx` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.mk.inj` | thm | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.mk.injEq` | thm | propext | Layer 0 |
| `GradedNonUniformity.GradeStructure.mk.noConfusion` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.noConfusion` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.noConfusionType` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradeStructure.recOn` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime` | induct | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.casesOn` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.ctorElim` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.ctorElimType` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.ctorIdx` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.noConfusion` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.noConfusionType` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.nonuniform.elim` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.nonuniform.noConfusion` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.nonuniform.sizeOf_spec` | thm | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.recOn` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.uniform.elim` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.uniform.inj` | thm | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.uniform.injEq` | thm | propext | Layer 0 |
| `GradedNonUniformity.GradingRegime.uniform.noConfusion` | def | (none) | Layer 0 |
| `GradedNonUniformity.GradingRegime.uniform.sizeOf_spec` | thm | (none) | Layer 0 |
| `GradedNonUniformity.HasGrowthGap` | def | (none) | Layer 0 |
| `GradedNonUniformity.IsNonUniformForward` | def | (none) | Layer 0 |
| `GradedNonUniformity.N_End_toy` | def | (none) | Layer 0 |
| `GradedNonUniformity.N_End_toy.eq_1` | thm | (none) | Layer 0 |
| `GradedNonUniformity.N_End_toy_mono` | thm | (none) | Layer 0 |
| `GradedNonUniformity.N_L_toy` | def | (none) | Layer 0 |
| `GradedNonUniformity.N_L_toy.eq_1` | thm | (none) | Layer 0 |
| `GradedNonUniformity.N_L_toy_mono` | thm | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading` | induct | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.bwd_bound` | thm | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.casesOn` | def | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.ctorIdx` | def | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.fwd_bound` | thm | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.k_bwd` | def | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.k_fwd` | def | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.mk.inj` | thm | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.mk.injEq` | thm | propext | Layer 0 |
| `GradedNonUniformity.UniformGrading.mk.noConfusion` | def | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.noConfusion` | def | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.noConfusionType` | def | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.recOn` | def | (none) | Layer 0 |
| `GradedNonUniformity.UniformGrading.toGradeStructure` | def | (none) | Layer 0 |
| `GradedNonUniformity.constantGradeStructure` | def | (none) | Layer 0 |
| `GradedNonUniformity.constantUniformGrading` | def | (none) | Layer 0 |
| `GradedNonUniformity.constant_is_uniform` | thm | (none) | Layer 0 |
| `GradedNonUniformity.constant_no_growth_gap` | thm | (none) | Layer 0 |
| `GradedNonUniformity.growth_gap_at_grade_decidable` | thm | (none) | Layer 0 |
| `GradedNonUniformity.growth_gap_at_grade_decidable.match_1_1` | def | (none) | Layer 0 |
| `GradedNonUniformity.growth_gap_implies_nonuniform_at_shift` | thm | (none) | Layer 0 |
| `GradedNonUniformity.growth_gap_implies_not_uniform` | thm | (none) | Layer 0 |
| `GradedNonUniformity.growth_gap_refutes_bound` | thm | (none) | Layer 0 |
| `GradedNonUniformity.growth_gap_refutes_uniform_at_shift` | thm | (none) | Layer 0 |
| `GradedNonUniformity.injection_bound_implies_no_gap` | thm | (none) | Layer 0 |
| `GradedNonUniformity.injection_bound_implies_no_gap.match_1_1` | def | (none) | Layer 0 |
| `GradedNonUniformity.linearGradeStructure` | def | (none) | Layer 0 |
| `GradedNonUniformity.linear_uniform_at_any_shift` | thm | Quot.sound, propext | Layer 0 |
| `GradedNonUniformity.no_gap_implies_injection_bound` | thm | (none) | Layer 0 |
| `GradedNonUniformity.no_gap_implies_injection_bound.match_1_1` | def | (none) | Layer 0 |
| `GradedNonUniformity.nonuniform_compatible_with_gap` | thm | Quot.sound, propext | Layer 0 |
| `GradedNonUniformity.nonuniform_of_growth_gap_all_shifts` | thm | (none) | Layer 0 |
| `GradedNonUniformity.nonuniform_of_growth_gap_all_shifts.match_1_1` | def | (none) | Layer 0 |
| `GradedNonUniformity.per_grade_dichotomy` | thm | (none) | Layer 0 |
| `GradedNonUniformity.per_grade_dichotomy.match_1_1` | def | (none) | Layer 0 |
| `GradedNonUniformity.regime_A_inhabited` | thm | (none) | Layer 0 |
| `GradedNonUniformity.regime_B_inhabited` | thm | Quot.sound, propext | Layer 0 |
| `GradedNonUniformity.regime_nonuniform_all_gaps` | thm | (none) | Layer 0 |
| `GradedNonUniformity.regime_uniform_no_gap` | thm | (none) | Layer 0 |
| `GradedNonUniformity.regime_uniform_no_gap.match_1_1` | def | (none) | Layer 0 |
| `GradedNonUniformity.strong_nonuniform_from_all_shifts` | thm | (none) | Layer 0 |
| `GradedNonUniformity.strong_nonuniform_no_uniform` | thm | (none) | Layer 0 |
| `GradedNonUniformity.toyGradeStructure` | def | (none) | Layer 0 |
| `GradedNonUniformity.toy_growth_gap` | thm | (none) | Layer 0 |
| `GradedNonUniformity.toy_has_growth_gap` | thm | Quot.sound, propext | Layer 0 |
| `GradedNonUniformity.toy_is_nonuniform` | thm | Quot.sound, propext | Layer 0 |
| `GradedNonUniformity.uniform_injection_bound` | thm | (none) | Layer 0 |
| `GradedNonUniformity.uniform_no_growth_gap` | thm | (none) | Layer 0 |
| `GradedNonUniformity.uniform_no_growth_gap.match_1_1` | def | (none) | Layer 0 |
| `GradedNonUniformity.uniform_reverse_bound` | thm | (none) | Layer 0 |
| `GradedNonUniformity.uniform_two_sided_coupling` | thm | (none) | Layer 0 |
| `HierarchyProperness.ArithmeticHierarchy` | induct | (none) | Layer 0 |
| `HierarchyProperness.ArithmeticHierarchy.casesOn` | def | (none) | Layer 0 |
| `HierarchyProperness.ArithmeticHierarchy.ctorIdx` | def | (none) | Layer 0 |
| `HierarchyProperness.ArithmeticHierarchy.diagMember` | def | (none) | Layer 0 |
| `HierarchyProperness.ArithmeticHierarchy.diag_spec` | thm | (none) | Layer 0 |
| `HierarchyProperness.ArithmeticHierarchy.levelMember` | def | (none) | Layer 0 |
| `HierarchyProperness.ArithmeticHierarchy.mk.noConfusion` | def | (none) | Layer 0 |
| `HierarchyProperness.ArithmeticHierarchy.noConfusion` | def | (none) | Layer 0 |
| `HierarchyProperness.ArithmeticHierarchy.noConfusionType` | def | (none) | Layer 0 |
| `HierarchyProperness.ArithmeticHierarchy.recOn` | def | (none) | Layer 0 |
| `HierarchyProperness.hierarchy_all_levels_proper` | thm | (none) | Layer 0 |
| `HierarchyProperness.hierarchy_proper` | thm | (none) | Layer 0 |
| `HierarchyProperness.hierarchy_proper.match_1_1` | def | (none) | Layer 0 |
| `HierarchyProperness.hierarchy_proper_via_iff_absurd` | thm | (none) | Layer 0 |
| `HierarchyProperness.hierarchy_proper_via_iff_absurd.match_1_1` | def | (none) | Layer 0 |
| `HierarchyProperness.iff_not_self_absurd` | thm | (none) | Layer 0 |
| `HierarchyProperness.no_level_n_index` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.dcc_below` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.eigenspace` | def | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.eigenspace_ne_bot` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.eigenspace_ne_top` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.eigenspace_prefixed` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.mk.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.CompactOperatorData.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.F_orbitChain_le` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.Four` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.Four.bot.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.bot.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.Four.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.ctorElim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.ctorElimType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.high.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.high.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.Four.low.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.low.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.Four.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.toCtorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.top.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Four.top.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData.mk.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData.orbit_proper` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData.orbit_stabilizes` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData.start` | def | (none) | Layer 0 |
| `ISPOperatorBridge.GeneralOrbitData.start_ne_bot` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.HasISP` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.F_cocontinuous` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.F_continuous` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.le_omega_inf` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.le_omega_sup` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.mk.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.omega_inf` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.omega_inf_le` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.omega_sup` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.omega_sup_le` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLattice.toISPLatticeCore` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.F` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.F_bot` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.F_mono` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.F_top` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.bot` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.bot_le` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.bot_ne_top` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.inf` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.inf_le_left` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.inf_le_right` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.le` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.le_antisymm` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.le_inf` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.le_refl` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.le_sup_left` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.le_sup_right` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.le_top` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.le_trans` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.mk.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.sup` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.sup_le` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ISPLatticeCore.top` | def | (none) | Layer 0 |
| `ISPOperatorBridge.IsFixedPoint` | def | (none) | Layer 0 |
| `ISPOperatorBridge.IsNontrivial` | def | (none) | Layer 0 |
| `ISPOperatorBridge.IsPostFixed` | def | (none) | Layer 0 |
| `ISPOperatorBridge.IsPreFixed` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.ctorElim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.ctorElimType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.dccDeflation.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.dccDeflation.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.deflation.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.deflation.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.direct.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.direct.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.ivt.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.ivt.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.orbitChainCond.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.orbitChainCond.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.LatticeCondition.toCtorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.NormalOperatorData` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.NormalOperatorData.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.NormalOperatorData.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.NormalOperatorData.mk.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.NormalOperatorData.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.NormalOperatorData.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.NormalOperatorData.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.NormalOperatorData.spectral_fixed` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.NormalOperatorData.spectral_nontrivial` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.NormalOperatorData.spectral_sub` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.compact.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.compact.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.ctorElim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.ctorElimType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.general.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.general.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.normal.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.normal.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.polyCompact.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.polyCompact.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.OperatorClass.toCtorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.dcc_below` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.mk.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.refined_eigenspace` | def | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.refined_ne_bot` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.refined_ne_top` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.PolyCompactOperatorData.refined_prefixed` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.bot.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.bot.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.ctorElim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.ctorElimType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.mid.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.mid.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.toCtorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.top.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.ThreeB.top.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.Two` | induct | (none) | Layer 0 |
| `ISPOperatorBridge.Two.bot.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Two.bot.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.Two.casesOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Two.ctorElim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Two.ctorElimType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Two.ctorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Two.noConfusion` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Two.noConfusionType` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Two.recOn` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Two.toCtorIdx` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Two.top.elim` | def | (none) | Layer 0 |
| `ISPOperatorBridge.Two.top.sizeOf_spec` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.classification_exhaustive` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.classifiesTo` | def | (none) | Layer 0 |
| `ISPOperatorBridge.classifiesTo.match_1` | def | (none) | Layer 0 |
| `ISPOperatorBridge.compact_isp` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.compact_subsumes_by_polycompact` | def | (none) | Layer 0 |
| `ISPOperatorBridge.compact_yields_deflation_setup` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.deflationChain` | def | (none) | Layer 0 |
| `ISPOperatorBridge.deflationChain.match_1` | def | (none) | Layer 0 |
| `ISPOperatorBridge.deflationChain_decreasing` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.deflationChain_le_start` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.deflationInf` | def | (none) | Layer 0 |
| `ISPOperatorBridge.deflationInf_is_fixed` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.deflation_vs_isp_in_four` | thm | propext | Layer 0 |
| `ISPOperatorBridge.fixed_is_postfixed` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.fixed_is_prefixed` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.four_deflation_collapses` | thm | propext | Layer 0 |
| `ISPOperatorBridge.four_has_isp` | thm | propext | Layer 0 |
| `ISPOperatorBridge.four_has_proper_prefixed` | thm | propext | Layer 0 |
| `ISPOperatorBridge.four_no_nontrivial_fixed` | thm | propext | Layer 0 |
| `ISPOperatorBridge.four_no_nontrivial_fixed.match_1_1` | def | propext | Layer 0 |
| `ISPOperatorBridge.general_isp` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.instISPLatticeCoreFour` | def | propext | Layer 0 |
| `ISPOperatorBridge.instISPLatticeCoreThreeB` | def | propext | Layer 0 |
| `ISPOperatorBridge.instISPLatticeCoreTwo` | def | (none) | Layer 0 |
| `ISPOperatorBridge.instISPLatticeFour` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `ISPOperatorBridge.instISPLatticeThreeB` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `ISPOperatorBridge.instISPLatticeTwo` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `ISPOperatorBridge.le_orbitChain` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.nonexamples_independent` | thm | propext | Layer 0 |
| `ISPOperatorBridge.normal_gives_ivt_data` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.normal_isp` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.normal_trivializes_ivt` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.orbitChain` | def | (none) | Layer 0 |
| `ISPOperatorBridge.orbitChain_mono` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.orbitChain_ne_bot` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.polycompact_isp` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.postfixed_insufficient_for_isp` | thm | propext | Layer 0 |
| `ISPOperatorBridge.stabilized_is_invariant` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.threeB_mid_postfixed` | thm | propext | Layer 0 |
| `ISPOperatorBridge.threeB_no_isp` | thm | propext | Layer 0 |
| `ISPOperatorBridge.threeB_no_isp.match_1_1` | def | propext | Layer 0 |
| `ISPOperatorBridge.threeB_no_proper_prefixed` | thm | propext | Layer 0 |
| `ISPOperatorBridge.threeB_no_proper_prefixed.match_1_1` | def | propext | Layer 0 |
| `ISPOperatorBridge.two_no_isp` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.two_no_isp.match_1_1` | def | (none) | Layer 0 |
| `ISPOperatorBridge.two_no_proper_prefixed` | thm | (none) | Layer 0 |
| `ISPOperatorBridge.two_no_proper_prefixed.match_1_1` | def | (none) | Layer 0 |
| `InvariantSubspace.CompactCondition` | induct | (none) | Layer 0 |
| `InvariantSubspace.CompactCondition.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspace.CompactCondition.eigenspace_exists` | thm | (none) | Layer 0 |
| `InvariantSubspace.CompactCondition.recOn` | def | (none) | Layer 0 |
| `InvariantSubspace.HasIntermediateElement` | def | (none) | Layer 0 |
| `InvariantSubspace.HasNontrivialFixedPoint` | def | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice` | induct | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.F` | def | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.F_bot` | thm | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.F_mono` | thm | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.bot` | def | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.bot_le` | thm | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.bot_ne_top` | thm | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.ctorIdx` | def | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.le` | def | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.le_antisymm` | thm | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.le_refl` | thm | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.le_top` | thm | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.le_trans` | thm | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.mk.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.noConfusionType` | def | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.recOn` | def | (none) | Layer 0 |
| `InvariantSubspace.InvariantLattice.top` | def | (none) | Layer 0 |
| `InvariantSubspace.IsFixedPoint` | def | (none) | Layer 0 |
| `InvariantSubspace.IsNontrivial` | def | (none) | Layer 0 |
| `InvariantSubspace.SpectralCondition` | induct | (none) | Layer 0 |
| `InvariantSubspace.SpectralCondition.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspace.SpectralCondition.recOn` | def | (none) | Layer 0 |
| `InvariantSubspace.SpectralCondition.spectral_fixed_point` | thm | (none) | Layer 0 |
| `InvariantSubspace.Three` | induct | (none) | Layer 0 |
| `InvariantSubspace.Three.bot.elim` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.bot.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspace.Three.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.ctorElim` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.ctorElimType` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.ctorIdx` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.mid.elim` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.mid.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspace.Three.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.noConfusionType` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.recOn` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.toCtorIdx` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.top.elim` | def | (none) | Layer 0 |
| `InvariantSubspace.Three.top.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspace.adamek_chain_gives_only_bot` | thm | (none) | Layer 0 |
| `InvariantSubspace.adamek_chain_trivial` | thm | (none) | Layer 0 |
| `InvariantSubspace.adamek_insufficient_for_isp` | thm | (none) | Layer 0 |
| `InvariantSubspace.adamek_insufficient_for_isp.match_1_1` | def | (none) | Layer 0 |
| `InvariantSubspace.bot_is_fixed_point` | thm | (none) | Layer 0 |
| `InvariantSubspace.compact_gives_nontrivial` | thm | (none) | Layer 0 |
| `InvariantSubspace.id_all_fixed` | thm | (none) | Layer 0 |
| `InvariantSubspace.id_nontrivial` | thm | (none) | Layer 0 |
| `InvariantSubspace.instInvariantLatticeBool` | def | (none) | Layer 0 |
| `InvariantSubspace.instInvariantLatticeThree` | def | (none) | Layer 0 |
| `InvariantSubspace.isp_bridge` | thm | (none) | Layer 0 |
| `InvariantSubspace.isp_bridge.match_1_1` | def | (none) | Layer 0 |
| `InvariantSubspace.isp_bridge.match_1_3` | def | (none) | Layer 0 |
| `InvariantSubspace.isp_independent_of_lattice` | thm | (none) | Layer 0 |
| `InvariantSubspace.iterateF` | def | (none) | Layer 0 |
| `InvariantSubspace.iterateF.match_1` | def | (none) | Layer 0 |
| `InvariantSubspace.nontrivial_breaks_two_element` | thm | (none) | Layer 0 |
| `InvariantSubspace.spectral_gives_nontrivial` | thm | (none) | Layer 0 |
| `InvariantSubspace.three_element_has_nontrivial` | thm | (none) | Layer 0 |
| `InvariantSubspace.two_element_no_nontrivial` | thm | (none) | Layer 0 |
| `InvariantSubspace.two_element_no_nontrivial.match_1_1` | def | (none) | Layer 0 |
| `InvariantSubspace.two_element_obstruction` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType` | induct | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.ctorElim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.ctorElimType` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.ctorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.fromBot.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.fromBot.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.fromIntermediate.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.fromIntermediate.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.fromTop.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.fromTop.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.noConfusionType` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.recOn` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.ChainType.toCtorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice` | induct | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.F_cocontinuous` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.F_continuous` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.ctorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.le_omega_inf` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.le_omega_sup` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.mk.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.noConfusionType` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.omega_inf` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.omega_inf_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.omega_sup` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.omega_sup_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.recOn` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLattice.toDeepLatticeCore` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore` | induct | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.F` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.F_bot` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.F_mono` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.F_top` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.bot` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.bot_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.bot_ne_top` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.ctorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.inf` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.inf_le_left` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.inf_le_right` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.le` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.le_antisymm` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.le_inf` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.le_refl` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.le_sup_left` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.le_sup_right` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.le_top` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.le_trans` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.mk.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.noConfusionType` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.recOn` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.sup` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.sup_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.DeepLatticeCore.top` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.F_deflationChain` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.F_orbitChain_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.HasNontrivialFixedPoint` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.HasProperPreFixed` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.IsFixedPoint` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.IsNontrivial` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.IsPostFixed` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.IsPreFixed` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.IsProperPreFixed` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three` | induct | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.bot.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.bot.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.ctorElim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.ctorElimType` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.ctorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.mid.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.mid.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.noConfusionType` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.recOn` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.toCtorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.top.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Three.top.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two` | induct | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.bot.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.bot.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.ctorElim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.ctorElimType` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.ctorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.noConfusionType` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.recOn` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.toCtorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.top.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.Two.top.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.botChain` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.botChain_trivial` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.bot_is_fixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.bot_is_pre_fixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.bot_le_deflationChain` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.bot_le_deflationInf` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.chain_from_extreme_trivial` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.dcc_deflation_isp` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflationChain` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflationChain.match_1` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflationChain_decreasing` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflationChain_le_start` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflationInf` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflationInf_is_fixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflationInf_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflationInf_le_v` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflation_gives_isp` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.deflation_theorem` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.dualChain` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.dualChain_decreasing` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.dual_chain_insufficient` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.dual_chain_insufficient.match_1_1` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.dual_chain_trivial` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.finite_orbit_fixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.finite_orbit_gives_isp` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.fixed_below_deflationInf` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.instDeepLatticeCoreThree` | def | propext | Layer 0 |
| `InvariantSubspaceDeep.instDeepLatticeCoreTwo` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.instDeepLatticeThree` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `InvariantSubspaceDeep.instDeepLatticeTwo` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `InvariantSubspaceDeep.isp_independent_deep` | thm | propext | Layer 0 |
| `InvariantSubspaceDeep.lattice_ivt` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.le_orbitClosure` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.no_nontrivial_from_extremes` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.no_nontrivial_from_extremes.match_1_1` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.nontrivial_ivt` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.orbitChain` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.orbitChain_below_prefixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.orbitChain_mono` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.orbitClosure` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.orbitClosure_below_prefixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.orbitClosure_invariant` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.pre_and_post_is_fixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.three_deflationInf_ne_bot` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `InvariantSubspaceDeep.three_deflation_constant` | thm | propext | Layer 0 |
| `InvariantSubspaceDeep.three_has_nontrivial` | thm | propext | Layer 0 |
| `InvariantSubspaceDeep.three_has_proper_prefixed` | thm | propext | Layer 0 |
| `InvariantSubspaceDeep.topChain` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.topChain_trivial` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.top_is_fixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.top_is_post_fixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.two_no_nontrivial` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.two_no_nontrivial.match_1_1` | def | (none) | Layer 0 |
| `InvariantSubspaceDeep.two_no_proper_prefixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceDeep.two_no_proper_prefixed.match_1_1` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.F_orbitChain_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.F_orbitChain_le_shift` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.IsInvariant` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.IsNontrivial` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice` | induct | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.F_continuous` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.ctorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.le_omega_sup` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.mk.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.noConfusionType` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.omega_sup` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.omega_sup_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.recOn` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLattice.toOrbitLatticeCore` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore` | induct | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.F` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.F_bot` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.F_mono` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.bot` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.bot_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.bot_ne_top` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.ctorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.le` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.le_antisymm` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.le_refl` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.le_sup_left` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.le_sup_right` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.le_top` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.le_trans` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.mk.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.noConfusionType` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.recOn` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.sup` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.sup_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.OrbitLatticeCore.top` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three` | induct | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.bot.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.bot.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.casesOn` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.ctorElim` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.ctorElimType` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.ctorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.mid.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.mid.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.noConfusion` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.noConfusionType` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.recOn` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.toCtorIdx` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.top.elim` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.Three.top.sizeOf_spec` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.instOrbitLatticeBool` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `InvariantSubspaceOrbits.instOrbitLatticeCoreBool` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.instOrbitLatticeCoreThree` | def | propext | Layer 0 |
| `InvariantSubspaceOrbits.instOrbitLatticeThree` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `InvariantSubspaceOrbits.invariant_is_orbit_fixed` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.isp_orbit_reduction` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.le_orbitChain` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.le_orbitClosure` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.omega_sup_F_orbitChain_le` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.omega_sup_shift` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbitChain` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbitChain.match_1` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbitChain_le_add` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbitChain_le_orbitClosure` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbitChain_mono` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbitChain_stable_after` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbitClosure` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbitClosure_eq_stabilized` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbitClosure_ne_bot` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbit_closure_invariant` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbit_failure_modes` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.orbit_isp_independent` | thm | propext | Layer 0 |
| `InvariantSubspaceOrbits.orbit_nontrivial_if_bounded` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.stabilized_is_invariant` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.stabilized_ne_bot` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.three_orbit_nontrivial` | thm | propext | Layer 0 |
| `InvariantSubspaceOrbits.three_orbit_stabilizes` | thm | propext | Layer 0 |
| `InvariantSubspaceOrbits.two_element_no_nontrivial` | thm | (none) | Layer 0 |
| `InvariantSubspaceOrbits.two_element_no_nontrivial.match_1_1` | def | (none) | Layer 0 |
| `InvariantSubspaceOrbits.two_element_orbit_at_top` | thm | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem` | induct | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.T` | def | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.T_decide` | def | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.T_decide_spec` | thm | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.U` | def | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.casesOn` | def | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.ctorIdx` | def | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.eval_det` | thm | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.eval_rel` | def | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.halts` | def | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.halts_def` | thm | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.mk.noConfusion` | def | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.noConfusion` | def | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.noConfusionType` | def | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.normal_form_bwd` | thm | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.normal_form_fwd` | thm | (none) | Layer 0 |
| `KleeneNormalForm.KleeneSystem.recOn` | def | (none) | Layer 0 |
| `KleeneNormalForm.MarkovT` | def | (none) | Layer 0 |
| `KleeneNormalForm.double_neg_halts` | thm | (none) | Layer 0 |
| `KleeneNormalForm.double_neg_halts.match_1_1` | def | (none) | Layer 0 |
| `KleeneNormalForm.halts_iff_trace` | thm | (none) | Layer 0 |
| `KleeneNormalForm.halts_iff_trace.match_1_1` | def | (none) | Layer 0 |
| `KleeneNormalForm.markov_halts` | thm | (none) | Layer 0 |
| `KleeneNormalForm.normal_form_complete` | thm | (none) | Layer 0 |
| `KleeneNormalForm.normal_form_sound` | thm | (none) | Layer 0 |
| `KleeneNormalForm.t_decidable` | thm | (none) | Layer 0 |
| `KleeneNormalForm.trace_gives_output` | thm | (none) | Layer 0 |
| `KleeneNormalForm.trace_output_unique` | thm | (none) | Layer 0 |
| `KripkeCountermodel.KProp` | induct | (none) | Layer 0 |
| `KripkeCountermodel.KProp.at_w₀` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.at_w₁` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.casesOn` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.conj` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.conj.match_1` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.ctorIdx` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.disj` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.imp` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.imp.match_1` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.mk.inj` | thm | (none) | Layer 0 |
| `KripkeCountermodel.KProp.mk.injEq` | thm | propext | Layer 0 |
| `KripkeCountermodel.KProp.mk.noConfusion` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `KripkeCountermodel.KProp.mono` | thm | (none) | Layer 0 |
| `KripkeCountermodel.KProp.neg` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.neg.match_1` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.noConfusion` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.noConfusionType` | def | (none) | Layer 0 |
| `KripkeCountermodel.KProp.recOn` | def | (none) | Layer 0 |
| `KripkeCountermodel.P_undet` | def | (none) | Layer 0 |
| `KripkeCountermodel.agree_at_w₁` | thm | (none) | Layer 0 |
| `KripkeCountermodel.diaconescu_global_step_fails` | thm | (none) | Layer 0 |
| `KripkeCountermodel.diaconescu_local_step` | thm | (none) | Layer 0 |
| `KripkeCountermodel.disagree_at_w₀` | thm | (none) | Layer 0 |
| `KripkeCountermodel.disagree_at_w₀_sym` | thm | (none) | Layer 0 |
| `KripkeCountermodel.em_fails_at_w₀` | thm | (none) | Layer 0 |
| `KripkeCountermodel.em_holds_at_w₁` | thm | (none) | Layer 0 |
| `KripkeCountermodel.em_not_derivable` | thm | (none) | Layer 0 |
| `KripkeCountermodel.kpred_U` | def | (none) | Layer 0 |
| `KripkeCountermodel.kpred_V` | def | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure` | induct | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.N_End` | def | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.N_End_mono` | thm | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.N_L` | def | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.N_L_mono` | thm | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.casesOn` | def | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.ctorIdx` | def | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.mk.inj` | thm | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.mk.injEq` | thm | propext | Layer 0 |
| `MesoscopicModel.GradeStructure.mk.noConfusion` | def | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.noConfusion` | def | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.noConfusionType` | def | (none) | Layer 0 |
| `MesoscopicModel.GradeStructure.recOn` | def | (none) | Layer 0 |
| `MesoscopicModel.HasGrowthGap` | def | (none) | Layer 0 |
| `MesoscopicModel.IsNonUniformForward` | def | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness` | induct | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.casesOn` | def | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.count_End` | def | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.count_Val` | def | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.ctorIdx` | def | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.gap_all` | thm | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.mk.inj` | thm | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.mk.injEq` | thm | propext | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.mk.noConfusion` | def | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.mono_End` | thm | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.mono_Val` | thm | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.noConfusion` | def | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.noConfusionType` | def | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.nonuniform` | thm | (none) | Layer 0 |
| `MesoscopicModel.MesoscopicWitness.recOn` | def | (none) | Layer 0 |
| `MesoscopicModel.N_End` | def | (none) | Layer 0 |
| `MesoscopicModel.N_End_at_0` | thm | (none) | Layer 0 |
| `MesoscopicModel.N_End_at_1` | thm | (none) | Layer 0 |
| `MesoscopicModel.N_End_mono` | thm | Quot.sound, propext | Layer 0 |
| `MesoscopicModel.N_Val` | def | (none) | Layer 0 |
| `MesoscopicModel.N_Val_at_0` | thm | (none) | Layer 0 |
| `MesoscopicModel.N_Val_at_1` | thm | (none) | Layer 0 |
| `MesoscopicModel.N_Val_at_2` | thm | (none) | Layer 0 |
| `MesoscopicModel.N_Val_ge_2` | thm | Quot.sound, propext | Layer 0 |
| `MesoscopicModel.N_Val_mono` | thm | Quot.sound, propext | Layer 0 |
| `MesoscopicModel.N_Val_pos` | thm | (none) | Layer 0 |
| `MesoscopicModel.encoding_overhead` | def | (none) | Layer 0 |
| `MesoscopicModel.encoding_overhead_nonconstant` | thm | (none) | Layer 0 |
| `MesoscopicModel.encoding_overhead_unbounded` | thm | Quot.sound, propext | Layer 0 |
| `MesoscopicModel.gap_g0_c0` | thm | (none) | Layer 0 |
| `MesoscopicModel.gap_g1_c0` | thm | (none) | Layer 0 |
| `MesoscopicModel.gap_g1_c1` | thm | (none) | Layer 0 |
| `MesoscopicModel.gap_g1_c5` | thm | (none) | Layer 0 |
| `MesoscopicModel.gap_g1_c5'` | thm | (none) | Layer 0 |
| `MesoscopicModel.mesoGradeStructure` | def | Quot.sound, propext | Layer 0 |
| `MesoscopicModel.meso_dominates_toy_g1` | thm | (none) | Layer 0 |
| `MesoscopicModel.meso_gap_at_g2` | thm | (none) | Layer 0 |
| `MesoscopicModel.meso_has_growth_gap` | thm | Quot.sound, propext | Layer 0 |
| `MesoscopicModel.meso_has_growth_gap_c0` | thm | (none) | Layer 0 |
| `MesoscopicModel.meso_has_growth_gap_c5` | thm | (none) | Layer 0 |
| `MesoscopicModel.meso_is_nonuniform` | thm | Quot.sound, propext | Layer 0 |
| `MesoscopicModel.meso_strongly_nonuniform` | thm | Quot.sound, propext | Layer 0 |
| `MesoscopicModel.mesoscopicWitness` | def | Quot.sound, propext | Layer 0 |
| `MesoscopicModel.no_gap_g1_c6` | thm | (none) | Layer 0 |
| `MesoscopicModel.nonuniform_distortion` | thm | Quot.sound, propext | Layer 0 |
| `MesoscopicModel.nonuniform_distortion.match_1_1` | def | (none) | Layer 0 |
| `ModalityIndexed.em_gives_stable_diaconescu` | def | (none) | Layer 0 |
| `ModalityIndexed.pred_U_stable_of_stable` | def | (none) | Layer 0 |
| `ModalityIndexed.pred_V_stable_of_stable` | def | (none) | Layer 0 |
| `ModalityIndexed.stable_choice_bool` | def | (none) | Layer 0 |
| `ModalityIndexed.stable_choice_bool.match_1` | def | (none) | Layer 0 |
| `ModalityIndexed.stable_choice_bool.match_3` | def | (none) | Layer 0 |
| `ModalityIndexed.stable_choice_bool.match_5` | def | (none) | Layer 0 |
| `ModalityIndexed.stable_choice_bool.match_7` | def | (none) | Layer 0 |
| `ModalityIndexed.stable_diaconescu_gives_em` | thm | (none) | Layer 0 |
| `ModalityIndexed.stable_gives_em` | thm | (none) | Layer 0 |
| `ModalityIndexed.stable_gives_em.match_1_1` | def | (none) | Layer 0 |
| `ModalityIndexed.stable_of_pred_U_stable` | def | (none) | Layer 0 |
| `ModalityIndexed.stable_of_pred_V_stable` | def | (none) | Layer 0 |
| `Myhill.bffBwd` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffBwd_bffFwd` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffBwd_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffBwd_total` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffFwd` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffFwd_bffBwd` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffFwd_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffFwd_mem` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffFwd_total` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState.congr_simp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState.eq_2` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState.eq_def` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState.match_1` | def | (none) | Layer 0 |
| `Myhill.bffState_R` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState_mem_mono` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState_mono` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState_nodup_fst` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState_nodup_snd` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffState_succ` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffStep` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffStep.congr_simp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffStep.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffStep_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.bffStep_computable.match_1_1` | def | (none) | Layer 0 |
| `Myhill.bffStep_prefix` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.effective_myhill_general` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.effective_myhill_nat` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.findFreshBwd` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.findFreshBwd.congr_simp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.findFreshBwd_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.findFreshBwd_computable.match_1_1` | def | (none) | Layer 0 |
| `Myhill.findFreshBwd_exists` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.findFreshBwd_exists.match_1_2` | def | (none) | Layer 0 |
| `Myhill.findFreshBwd_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.findFreshFwd` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.findFreshFwd.congr_simp` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.findFreshFwd_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.findFreshFwd_computable.match_1_1` | def | (none) | Layer 0 |
| `Myhill.findFreshFwd_exists` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.findFreshFwd_exists.match_1_2` | def | (none) | Layer 0 |
| `Myhill.findFreshFwd_spec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.inDomain` | def | (none) | Layer 0 |
| `Myhill.inDomain.eq_1` | thm | (none) | Layer 0 |
| `Myhill.inDomain_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.inDomain_computable.match_1_1` | def | (none) | Layer 0 |
| `Myhill.inDomain_mono` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.inDomain_mono.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.inRange` | def | (none) | Layer 0 |
| `Myhill.inRange.eq_1` | thm | (none) | Layer 0 |
| `Myhill.inRange_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.inRange_computable.match_1_1` | def | (none) | Layer 0 |
| `Myhill.inRange_mono` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.inRange_mono.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.lookupBwd` | def | (none) | Layer 0 |
| `Myhill.lookupBwd.eq_1` | thm | (none) | Layer 0 |
| `Myhill.lookupBwd_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.lookupBwd_computable.match_1_1` | def | (none) | Layer 0 |
| `Myhill.lookupFwd` | def | (none) | Layer 0 |
| `Myhill.lookupFwd.eq_1` | thm | (none) | Layer 0 |
| `Myhill.lookupFwd_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `Myhill.lookupFwd_computable.match_1_1` | def | (none) | Layer 0 |
| `Myhill.lookupFwd_mem` | thm | Quot.sound, propext | Layer 0 |
| `OmegaAlg.OmegaAlgebra.ComplexityClass` | induct | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.ComplexityClass.casesOn` | def | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.ComplexityClass.closed_comp` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.ComplexityClass.contains_id` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.ComplexityClass.recOn` | def | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.IsEpi` | def | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.OmegaClosed` | def | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.cur_injective` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.fwd_mono` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.instReflCatUnit` | def | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omegaOrbit` | def | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omegaOrbit_omega_closed` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omegaOrbit_omega_closed.match_1_1` | def | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_algebraic_summary` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_cascade_pair` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_closed_comp` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_closed_contains_quine` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_closed_iterate` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_closed_iterate.match_1_1` | def | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_comp_expansion` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_composition_relation` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_determines_post_selfApp` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_eq_implies_post_selfApp_eq` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_existence_uniqueness` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_id` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_id_fixed_point` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_injective_iff_selfApp_cancels_endo` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_injective_implies_selfApp_cancels` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_injective_of_selfApp_cancels` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_injective_of_selfApp_epi` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_is_solution` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_left_assoc` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_of_omega` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_of_omega_fixed_point` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_trivial` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_trivial_injective` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.omega_unique_solution` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.post_selfApp_determines_wL_omega` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.quine_orbit_chain` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.selfApp_epi_implies_f_eq` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.selfApp_trivial_epi` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.solution_unique` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.solutions_equal` | thm | (none) | Layer 0 |
| `OmegaAlg.OmegaAlgebra.trivial_model_satisfiable` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflCat` | induct | (none) | Layer 0 |
| `OmegaAlg.ReflCat.Hom` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.assoc` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflCat.casesOn` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.ccomp` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.cid` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.comp_id` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflCat.ctorIdx` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.cur` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.cur_unc` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflCat.id_comp` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflCat.ihom` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.mk.noConfusion` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.noConfusion` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.noConfusionType` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.recOn` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.tensor` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.unc` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.unc_cur` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflCat.unc_nat` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflCat.wL` | def | (none) | Layer 0 |
| `OmegaAlg.ReflCat.wL_comp` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflCat.wL_id` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflData` | induct | (none) | Layer 0 |
| `OmegaAlg.ReflData.bwd` | def | (none) | Layer 0 |
| `OmegaAlg.ReflData.bwd_fwd` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflData.casesOn` | def | (none) | Layer 0 |
| `OmegaAlg.ReflData.ctorIdx` | def | (none) | Layer 0 |
| `OmegaAlg.ReflData.fwd` | def | (none) | Layer 0 |
| `OmegaAlg.ReflData.fwd_bwd` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflData.mk.inj` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflData.mk.injEq` | thm | propext | Layer 0 |
| `OmegaAlg.ReflData.mk.noConfusion` | def | (none) | Layer 0 |
| `OmegaAlg.ReflData.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `OmegaAlg.ReflData.noConfusion` | def | (none) | Layer 0 |
| `OmegaAlg.ReflData.noConfusionType` | def | (none) | Layer 0 |
| `OmegaAlg.ReflData.recOn` | def | (none) | Layer 0 |
| `OmegaAlg.omega` | def | (none) | Layer 0 |
| `OmegaAlg.omega_fixed_point` | thm | (none) | Layer 0 |
| `OmegaAlg.reflexiveCurry` | def | (none) | Layer 0 |
| `OmegaAlg.selfApp` | def | (none) | Layer 0 |
| `OmegaAlg.unc_injective` | thm | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification` | induct | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.casesOn` | def | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.ctorIdx` | def | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.gap` | thm | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.mk.inj` | thm | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.mk.injEq` | thm | propext | Layer 0 |
| `OracleSemantics.GrowthGapClassification.mk.noConfusion` | def | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.nProg` | def | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.nVal` | def | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.noConfusion` | def | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.noConfusionType` | def | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.oracle_invariant` | thm | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.overhead` | def | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.recOn` | def | (none) | Layer 0 |
| `OracleSemantics.GrowthGapClassification.syntactic` | thm | (none) | Layer 0 |
| `OracleSemantics.HasGrowthGap` | def | (none) | Layer 0 |
| `OracleSemantics.NEnd` | def | (none) | Layer 0 |
| `OracleSemantics.NEnd_mono` | thm | Quot.sound, propext | Layer 0 |
| `OracleSemantics.NVal` | def | (none) | Layer 0 |
| `OracleSemantics.NVal_ge_2` | thm | Quot.sound, propext | Layer 0 |
| `OracleSemantics.NVal_mono` | thm | Quot.sound, propext | Layer 0 |
| `OracleSemantics.NVal_pos` | thm | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty` | induct | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.casesOn` | def | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.ctorIdx` | def | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.large` | thm | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.mk.inj` | thm | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.mk.injEq` | thm | propext | Layer 0 |
| `OracleSemantics.NaturalProofProperty.mk.noConfusion` | def | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.noConfusion` | def | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.noConfusionType` | def | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.property` | def | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.recOn` | def | (none) | Layer 0 |
| `OracleSemantics.NaturalProofProperty.useful` | thm | (none) | Layer 0 |
| `OracleSemantics.Oracle` | def | (none) | Layer 0 |
| `OracleSemantics.OracleModel` | induct | (none) | Layer 0 |
| `OracleSemantics.OracleModel.casesOn` | def | (none) | Layer 0 |
| `OracleSemantics.OracleModel.ctorIdx` | def | (none) | Layer 0 |
| `OracleSemantics.OracleModel.mk.inj` | thm | (none) | Layer 0 |
| `OracleSemantics.OracleModel.mk.injEq` | thm | propext | Layer 0 |
| `OracleSemantics.OracleModel.mk.noConfusion` | def | (none) | Layer 0 |
| `OracleSemantics.OracleModel.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `OracleSemantics.OracleModel.nProg` | def | (none) | Layer 0 |
| `OracleSemantics.OracleModel.nProg_mono` | thm | (none) | Layer 0 |
| `OracleSemantics.OracleModel.nVal` | def | (none) | Layer 0 |
| `OracleSemantics.OracleModel.nVal_mono` | thm | (none) | Layer 0 |
| `OracleSemantics.OracleModel.noConfusion` | def | (none) | Layer 0 |
| `OracleSemantics.OracleModel.noConfusionType` | def | (none) | Layer 0 |
| `OracleSemantics.OracleModel.oracle` | def | (none) | Layer 0 |
| `OracleSemantics.OracleModel.recOn` | def | (none) | Layer 0 |
| `OracleSemantics.OracleModel.swapOracle` | def | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic` | induct | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.casesOn` | def | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.ctorIdx` | def | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.gap_is_counting` | thm | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.gap_relativizes` | thm | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.has_gap` | thm | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.mk.inj` | thm | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.mk.injEq` | thm | propext | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.mk.noConfusion` | def | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.model` | def | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.noConfusion` | def | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.noConfusionType` | def | (none) | Layer 0 |
| `OracleSemantics.RelativizationDiagnostic.recOn` | def | (none) | Layer 0 |
| `OracleSemantics.Relativizes` | def | (none) | Layer 0 |
| `OracleSemantics.alternatingOracle` | def | (none) | Layer 0 |
| `OracleSemantics.anti_compression_relativizes` | thm | (none) | Layer 0 |
| `OracleSemantics.binaryDiagnostic` | def | Quot.sound, propext | Layer 0 |
| `OracleSemantics.binaryOracleModel` | def | Quot.sound, propext | Layer 0 |
| `OracleSemantics.binary_growth_gap` | thm | Quot.sound, propext | Layer 0 |
| `OracleSemantics.binary_oracle_gap` | thm | Quot.sound, propext | Layer 0 |
| `OracleSemantics.binary_oracle_gap_any_oracle` | thm | Quot.sound, propext | Layer 0 |
| `OracleSemantics.conservativity` | thm | Quot.sound, propext | Layer 0 |
| `OracleSemantics.gap_trivial_eq_alternating` | thm | Quot.sound, propext | Layer 0 |
| `OracleSemantics.growthGapProperty` | def | (none) | Layer 0 |
| `OracleSemantics.growthGapProperty.match_1` | def | (none) | Layer 0 |
| `OracleSemantics.growth_gap_global_not_local` | thm | (none) | Layer 0 |
| `OracleSemantics.growth_gap_is_counting_property` | thm | (none) | Layer 0 |
| `OracleSemantics.growth_gap_is_relativizing` | thm | (none) | Layer 0 |
| `OracleSemantics.growth_gap_oracle_independent` | thm | (none) | Layer 0 |
| `OracleSemantics.growth_gap_relativizes` | thm | (none) | Layer 0 |
| `OracleSemantics.injection_bound_is_relativizing` | thm | (none) | Layer 0 |
| `OracleSemantics.no_growth_gap_is_relativizing` | thm | (none) | Layer 0 |
| `OracleSemantics.no_growth_gap_relativizes` | thm | (none) | Layer 0 |
| `OracleSemantics.oracle_invariance_conservativity` | thm | Quot.sound, propext | Layer 0 |
| `OracleSemantics.oracle_irrelevance` | thm | (none) | Layer 0 |
| `OracleSemantics.relativizing_cannot_separate` | thm | (none) | Layer 0 |
| `OracleSemantics.separation_barrier` | thm | (none) | Layer 0 |
| `OracleSemantics.strong_nonuniform_is_relativizing` | thm | (none) | Layer 0 |
| `OracleSemantics.swap_changes_oracle` | thm | (none) | Layer 0 |
| `OracleSemantics.swap_preserves_nProg` | thm | (none) | Layer 0 |
| `OracleSemantics.swap_preserves_nVal` | thm | (none) | Layer 0 |
| `OracleSemantics.swap_same_nProg` | thm | (none) | Layer 0 |
| `OracleSemantics.swap_swap` | thm | (none) | Layer 0 |
| `OracleSemantics.trivialOracle` | def | (none) | Layer 0 |
| `OracleSemantics.trivialOracleModel` | def | (none) | Layer 0 |
| `OracleSemantics.trivial_no_gap` | thm | (none) | Layer 0 |
| `OracleSemantics.trivial_no_gap.match_1_1` | def | (none) | Layer 0 |
| `PartrecCodeInstance.codeProg` | def | (none) | Layer 0 |
| `PartrecCodeInstance.codeProg.eq_1` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.codeProg_mono` | thm | Quot.sound, propext | Layer 0 |
| `PartrecCodeInstance.codeProg_rho` | thm | Quot.sound, propext | Layer 0 |
| `PartrecCodeInstance.codeRho` | def | propext | Layer 0 |
| `PartrecCodeInstance.codeRho.eq_1` | thm | propext | Layer 0 |
| `PartrecCodeInstance.codeRho_mono` | thm | Quot.sound, propext | Layer 0 |
| `PartrecCodeInstance.codeRho_not_linear` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.codeRho_not_linear.match_1_1` | def | propext | Layer 0 |
| `PartrecCodeInstance.codeRho_superlinear` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.codeSize` | def | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize.eq_1` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize.eq_2` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize.eq_3` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize.eq_4` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize.eq_5` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize.eq_6` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize.eq_7` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize.eq_8` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize.eq_def` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize.match_1` | def | (none) | Layer 0 |
| `PartrecCodeInstance.codeSize_pos` | thm | Quot.sound, propext | Layer 0 |
| `PartrecCodeInstance.codeSize_pos.match_1_1` | def | (none) | Layer 0 |
| `PartrecCodeInstance.code_injection` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.const_codeSize` | thm | Quot.sound, propext | Layer 0 |
| `PartrecCodeInstance.const_codeSize.match_1_1` | def | (none) | Layer 0 |
| `PartrecCodeInstance.distinct_functions_distinct_codes` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.eval_lookupCode` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.eval_lookupCode.match_1_1` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.fin_function_bounded_code` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.fin_function_code_exists` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.fin_function_computable` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.fin_function_primrec` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.general_code_exists` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.lookupCode` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.lookupCode.eq_1` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.lookupCode.eq_2` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.lookupCode.eq_3` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.lookupCode.eq_def` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.lookupCode.match_1` | def | (none) | Layer 0 |
| `PartrecCodeInstance.lookupCode_codeSize_bound` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.lookupCode_codeSize_bound.match_1_13` | def | Classical.choice, Quot.sound, propext | Layer 2 |
| `PartrecCodeInstance.lookupOverhead` | def | (none) | Layer 0 |
| `PartrecCodeInstance.lookupOverhead.eq_1` | thm | (none) | Layer 0 |
| `PartrecCodeInstance.partrecBinaryModel` | def | Quot.sound, propext | Layer 0 |
| `PartrecCodeInstance.partrec_semantic_capacity` | thm | Quot.sound, propext | Layer 0 |
| `PartrecCodeInstance.tower_beats_overhead` | thm | Classical.choice, Quot.sound, propext | Layer 2 |
| `PolyMarkov.BridgeModel` | induct | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.casesOn` | def | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.ctorIdx` | def | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.finder_to_decider` | thm | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.mk.inj` | thm | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.mk.injEq` | thm | propext | Layer 0 |
| `PolyMarkov.BridgeModel.mk.noConfusion` | def | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.noConfusion` | def | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.noConfusionType` | def | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.recOn` | def | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.search_to_decision` | thm | (none) | Layer 0 |
| `PolyMarkov.BridgeModel.toCompModel` | def | (none) | Layer 0 |
| `PolyMarkov.CompModel` | induct | (none) | Layer 0 |
| `PolyMarkov.CompModel.Prog` | def | (none) | Layer 0 |
| `PolyMarkov.CompModel.casesOn` | def | (none) | Layer 0 |
| `PolyMarkov.CompModel.ctorIdx` | def | (none) | Layer 0 |
| `PolyMarkov.CompModel.mk.inj` | thm | (none) | Layer 0 |
| `PolyMarkov.CompModel.mk.injEq` | thm | propext | Layer 0 |
| `PolyMarkov.CompModel.mk.noConfusion` | def | (none) | Layer 0 |
| `PolyMarkov.CompModel.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `PolyMarkov.CompModel.mono` | thm | (none) | Layer 0 |
| `PolyMarkov.CompModel.noConfusion` | def | (none) | Layer 0 |
| `PolyMarkov.CompModel.noConfusionType` | def | (none) | Layer 0 |
| `PolyMarkov.CompModel.recOn` | def | (none) | Layer 0 |
| `PolyMarkov.CompModel.run` | def | (none) | Layer 0 |
| `PolyMarkov.Decides` | def | (none) | Layer 0 |
| `PolyMarkov.InNP` | def | (none) | Layer 0 |
| `PolyMarkov.InP` | def | (none) | Layer 0 |
| `PolyMarkov.NPWitness` | induct | (none) | Layer 0 |
| `PolyMarkov.NPWitness.casesOn` | def | (none) | Layer 0 |
| `PolyMarkov.NPWitness.complete` | thm | (none) | Layer 0 |
| `PolyMarkov.NPWitness.ctorIdx` | def | (none) | Layer 0 |
| `PolyMarkov.NPWitness.mk.inj` | thm | (none) | Layer 0 |
| `PolyMarkov.NPWitness.mk.injEq` | thm | propext | Layer 0 |
| `PolyMarkov.NPWitness.mk.noConfusion` | def | (none) | Layer 0 |
| `PolyMarkov.NPWitness.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `PolyMarkov.NPWitness.noConfusion` | def | (none) | Layer 0 |
| `PolyMarkov.NPWitness.noConfusionType` | def | (none) | Layer 0 |
| `PolyMarkov.NPWitness.recOn` | def | (none) | Layer 0 |
| `PolyMarkov.NPWitness.sound` | thm | (none) | Layer 0 |
| `PolyMarkov.NPWitness.timeBound` | def | (none) | Layer 0 |
| `PolyMarkov.NPWitness.verifier` | def | (none) | Layer 0 |
| `PolyMarkov.NPWitness.witnessBound` | def | (none) | Layer 0 |
| `PolyMarkov.PEqNP` | def | (none) | Layer 0 |
| `PolyMarkov.PolyBound` | induct | (none) | Layer 0 |
| `PolyMarkov.PolyBound.C` | def | (none) | Layer 0 |
| `PolyMarkov.PolyBound.casesOn` | def | (none) | Layer 0 |
| `PolyMarkov.PolyBound.ctorIdx` | def | (none) | Layer 0 |
| `PolyMarkov.PolyBound.eval` | def | (none) | Layer 0 |
| `PolyMarkov.PolyBound.eval.eq_1` | thm | (none) | Layer 0 |
| `PolyMarkov.PolyBound.eval_pos` | thm | (none) | Layer 0 |
| `PolyMarkov.PolyBound.hC` | thm | (none) | Layer 0 |
| `PolyMarkov.PolyBound.k` | def | (none) | Layer 0 |
| `PolyMarkov.PolyBound.mk.inj` | thm | (none) | Layer 0 |
| `PolyMarkov.PolyBound.mk.injEq` | thm | propext | Layer 0 |
| `PolyMarkov.PolyBound.mk.noConfusion` | def | (none) | Layer 0 |
| `PolyMarkov.PolyBound.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `PolyMarkov.PolyBound.noConfusion` | def | (none) | Layer 0 |
| `PolyMarkov.PolyBound.noConfusionType` | def | (none) | Layer 0 |
| `PolyMarkov.PolyBound.recOn` | def | (none) | Layer 0 |
| `PolyMarkov.PolyMarkov` | def | (none) | Layer 0 |
| `PolyMarkov.UnboundedMarkov` | def | (none) | Layer 0 |
| `PolyMarkov.backward` | thm | (none) | Layer 0 |
| `PolyMarkov.bitSize` | def | (none) | Layer 0 |
| `PolyMarkov.bitSizeFuel` | def | (none) | Layer 0 |
| `PolyMarkov.bitSizeFuel.eq_def` | thm | (none) | Layer 0 |
| `PolyMarkov.bitSizeFuel.match_1` | def | (none) | Layer 0 |
| `PolyMarkov.bitSizeFuel_le_fuel` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.bitSizeFuel_le_fuel.match_1_1` | def | (none) | Layer 0 |
| `PolyMarkov.bitSize_le` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.forward` | thm | (none) | Layer 0 |
| `PolyMarkov.layer1_is_poly_layer1` | thm | (none) | Layer 0 |
| `PolyMarkov.markov_structural_parallel` | thm | (none) | Layer 0 |
| `PolyMarkov.n_lt_pow2_bitSize` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.n_lt_pow2_bitSizeFuel` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.n_lt_pow2_bitSizeFuel.match_1_1` | def | (none) | Layer 0 |
| `PolyMarkov.pair` | def | (none) | Layer 0 |
| `PolyMarkov.peqnp_consistent` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.poly_markov_iff_p_eq_np` | thm | (none) | Layer 0 |
| `PolyMarkov.polymarkov_consistent` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.pow2` | def | (none) | Layer 0 |
| `PolyMarkov.pow2.eq_1` | thm | (none) | Layer 0 |
| `PolyMarkov.pow2.eq_2` | thm | (none) | Layer 0 |
| `PolyMarkov.pow2.eq_def` | thm | (none) | Layer 0 |
| `PolyMarkov.pow2_eq` | thm | propext | Layer 0 |
| `PolyMarkov.pow2_mono` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.pow2_pos` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.pureSearch` | def | (none) | Layer 0 |
| `PolyMarkov.pureSearch.eq_def` | thm | (none) | Layer 0 |
| `PolyMarkov.pureSearch.match_1` | def | (none) | Layer 0 |
| `PolyMarkov.pureSearch.match_3` | def | (none) | Layer 0 |
| `PolyMarkov.pureSearch_complete` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.pureSearch_complete.match_1_1` | def | (none) | Layer 0 |
| `PolyMarkov.pureSearch_complete.match_1_5` | def | (none) | Layer 0 |
| `PolyMarkov.pureSearch_complete.match_1_8` | def | (none) | Layer 0 |
| `PolyMarkov.trivialComp` | def | (none) | Layer 0 |
| `PolyMarkov.trivialComp.eq_1` | thm | (none) | Layer 0 |
| `PolyMarkov.trivial_PEqNP` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.trivial_in_P` | thm | Quot.sound, propext | Layer 0 |
| `PolyMarkov.witness_lt_pow2` | thm | Quot.sound, propext | Layer 0 |
| `PostBackward.DovetailTotal` | def | (none) | Layer 0 |
| `PostBackward.IsCoRE` | def | (none) | Layer 0 |
| `PostBackward.IsDecidedBy` | def | (none) | Layer 0 |
| `PostBackward.IsRE` | def | (none) | Layer 0 |
| `PostBackward.IsTotalDecider` | def | (none) | Layer 0 |
| `PostBackward.MarkovHalting` | def | (none) | Layer 0 |
| `PostBackward.PostSystem` | induct | (none) | Layer 0 |
| `PostBackward.PostSystem.casesOn` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.ctorIdx` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.dovetail` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.dovetail_r_halts` | thm | (none) | Layer 0 |
| `PostBackward.PostSystem.dovetail_v_halts` | thm | (none) | Layer 0 |
| `PostBackward.PostSystem.eval_det` | thm | (none) | Layer 0 |
| `PostBackward.PostSystem.eval_rel` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.halts` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.halts_def` | thm | (none) | Layer 0 |
| `PostBackward.PostSystem.mk.noConfusion` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.noConfusion` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.noConfusionType` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.no_` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.recOn` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.yes` | def | (none) | Layer 0 |
| `PostBackward.PostSystem.yes_ne_no` | thm | (none) | Layer 0 |
| `PostBackward.dovetail_sound` | thm | (none) | Layer 0 |
| `PostBackward.dovetail_sound_em` | thm | (none) | Layer 0 |
| `PostBackward.dovetail_total_decides` | thm | (none) | Layer 0 |
| `PostBackward.dovetail_total_iff_em` | thm | (none) | Layer 0 |
| `PostBackward.em_gives_dovetail_total` | thm | (none) | Layer 0 |
| `PostBackward.em_implies_markov_post` | thm | (none) | Layer 0 |
| `PostBackward.em_to_total` | thm | (none) | Layer 0 |
| `PostBackward.markov_still_needs_em_for_total` | thm | (none) | Layer 0 |
| `PostBackward.post_backward_em` | thm | (none) | Layer 0 |
| `PostBackward.post_backward_needs_em_not_markov` | thm | (none) | Layer 0 |
| `PostBackward.post_constructive_core` | thm | (none) | Layer 0 |
| `PostBackward.total_to_em` | thm | (none) | Layer 0 |
| `PostForward.IsCoRE` | def | (none) | Layer 0 |
| `PostForward.IsDecider` | induct | (none) | Layer 0 |
| `PostForward.IsDecider.casesOn` | def | (none) | Layer 0 |
| `PostForward.IsDecider.correct_no` | thm | (none) | Layer 0 |
| `PostForward.IsDecider.correct_yes` | thm | (none) | Layer 0 |
| `PostForward.IsDecider.recOn` | def | (none) | Layer 0 |
| `PostForward.IsDecider.total` | thm | (none) | Layer 0 |
| `PostForward.IsRE` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem` | induct | (none) | Layer 0 |
| `PostForward.PostForwardSystem.casesOn` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.ctorIdx` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.eval_det` | thm | (none) | Layer 0 |
| `PostForward.PostForwardSystem.eval_rel` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.filter_no` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.filter_no_spec` | thm | (none) | Layer 0 |
| `PostForward.PostForwardSystem.filter_no_yes` | thm | (none) | Layer 0 |
| `PostForward.PostForwardSystem.filter_yes` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.filter_yes_no` | thm | (none) | Layer 0 |
| `PostForward.PostForwardSystem.filter_yes_spec` | thm | (none) | Layer 0 |
| `PostForward.PostForwardSystem.halts` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.halts_def` | thm | (none) | Layer 0 |
| `PostForward.PostForwardSystem.mk.noConfusion` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.noConfusion` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.noConfusionType` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.no_` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.recOn` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.yes` | def | (none) | Layer 0 |
| `PostForward.PostForwardSystem.yes_ne_no` | thm | (none) | Layer 0 |
| `PostForward.filter_no_is_core` | thm | (none) | Layer 0 |
| `PostForward.filter_yes_is_re` | thm | (none) | Layer 0 |
| `PostForward.post_forward` | thm | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering` | induct | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.casesOn` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.ctorIdx` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.eval_det` | thm | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.eval_rel` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.halts` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.halts_def` | thm | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.mk.noConfusion` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.noConfusion` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.noConfusionType` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.pair` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.recOn` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.smn` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.smn_spec` | thm | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.univ` | def | (none) | Layer 0 |
| `RogersBoundary.AcceptableNumbering.univ_spec` | thm | (none) | Layer 0 |
| `RogersBoundary.BridgeProg` | induct | (none) | Layer 0 |
| `RogersBoundary.BridgeProg.casesOn` | def | (none) | Layer 0 |
| `RogersBoundary.BridgeProg.ctorIdx` | def | (none) | Layer 0 |
| `RogersBoundary.BridgeProg.mk.inj` | thm | (none) | Layer 0 |
| `RogersBoundary.BridgeProg.mk.injEq` | thm | propext | Layer 0 |
| `RogersBoundary.BridgeProg.mk.noConfusion` | def | (none) | Layer 0 |
| `RogersBoundary.BridgeProg.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `RogersBoundary.BridgeProg.noConfusion` | def | (none) | Layer 0 |
| `RogersBoundary.BridgeProg.noConfusionType` | def | (none) | Layer 0 |
| `RogersBoundary.BridgeProg.prog` | def | (none) | Layer 0 |
| `RogersBoundary.BridgeProg.recOn` | def | (none) | Layer 0 |
| `RogersBoundary.BridgeProg.spec` | thm | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter` | induct | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter.casesOn` | def | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter.ctorIdx` | def | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter.interp` | def | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter.interp_spec` | thm | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter.mk.inj` | thm | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter.mk.injEq` | thm | propext | Layer 0 |
| `RogersBoundary.CrossInterpreter.mk.noConfusion` | def | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter.noConfusion` | def | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter.noConfusionType` | def | (none) | Layer 0 |
| `RogersBoundary.CrossInterpreter.recOn` | def | (none) | Layer 0 |
| `RogersBoundary.IsTranslation` | induct | (none) | Layer 0 |
| `RogersBoundary.IsTranslation.casesOn` | def | (none) | Layer 0 |
| `RogersBoundary.IsTranslation.correct` | thm | (none) | Layer 0 |
| `RogersBoundary.IsTranslation.recOn` | def | (none) | Layer 0 |
| `RogersBoundary.MarkovHalting` | def | (none) | Layer 0 |
| `RogersBoundary.RogersIso` | induct | (none) | Layer 0 |
| `RogersBoundary.RogersIso.backward` | def | (none) | Layer 0 |
| `RogersBoundary.RogersIso.backward_correct` | thm | (none) | Layer 0 |
| `RogersBoundary.RogersIso.casesOn` | def | (none) | Layer 0 |
| `RogersBoundary.RogersIso.ctorIdx` | def | (none) | Layer 0 |
| `RogersBoundary.RogersIso.forward` | def | (none) | Layer 0 |
| `RogersBoundary.RogersIso.forward_correct` | thm | (none) | Layer 0 |
| `RogersBoundary.RogersIso.mk.inj` | thm | (none) | Layer 0 |
| `RogersBoundary.RogersIso.mk.injEq` | thm | propext | Layer 0 |
| `RogersBoundary.RogersIso.mk.noConfusion` | def | (none) | Layer 0 |
| `RogersBoundary.RogersIso.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `RogersBoundary.RogersIso.noConfusion` | def | (none) | Layer 0 |
| `RogersBoundary.RogersIso.noConfusionType` | def | (none) | Layer 0 |
| `RogersBoundary.RogersIso.recOn` | def | (none) | Layer 0 |
| `RogersBoundary.bridgeOfCrossInterpreter` | def | (none) | Layer 0 |
| `RogersBoundary.em_implies_markov_rogers` | thm | (none) | Layer 0 |
| `RogersBoundary.mkIsTranslation` | def | (none) | Layer 0 |
| `RogersBoundary.mkTranslation` | def | (none) | Layer 0 |
| `RogersBoundary.rogers_from_cross_interpreters` | def | (none) | Layer 0 |
| `RogersBoundary.rogers_iso_classical` | def | (none) | Layer 0 |
| `RogersBoundary.rogers_iso_constructive` | def | (none) | Layer 0 |
| `RogersBoundary.rogers_iso_markov` | def | (none) | Layer 0 |
| `RogersBoundary.roundtrip_extensional` | thm | (none) | Layer 0 |
| `RogersBoundary.selfBridge` | def | (none) | Layer 0 |
| `RogersBoundary.self_translation_correct` | thm | (none) | Layer 0 |
| `RogersBoundary.translation_correct` | thm | (none) | Layer 0 |
| `RogersBoundary.translation_not_not_total` | thm | propext | Layer 0 |
| `RogersBoundary.translation_preserves_divergence` | thm | propext | Layer 0 |
| `RogersBoundary.translation_preserves_halting` | thm | propext | Layer 0 |
| `RogersBoundary.translation_roundtrip` | thm | (none) | Layer 0 |
| `RogersBoundary.translation_total_markov` | thm | propext | Layer 0 |
| `Smn.SmnSystem` | induct | (none) | Layer 0 |
| `Smn.SmnSystem.casesOn` | def | (none) | Layer 0 |
| `Smn.SmnSystem.ctorIdx` | def | (none) | Layer 0 |
| `Smn.SmnSystem.eval_det` | thm | (none) | Layer 0 |
| `Smn.SmnSystem.eval_rel` | def | (none) | Layer 0 |
| `Smn.SmnSystem.fst` | def | (none) | Layer 0 |
| `Smn.SmnSystem.mk.noConfusion` | def | (none) | Layer 0 |
| `Smn.SmnSystem.noConfusion` | def | (none) | Layer 0 |
| `Smn.SmnSystem.noConfusionType` | def | (none) | Layer 0 |
| `Smn.SmnSystem.pair` | def | (none) | Layer 0 |
| `Smn.SmnSystem.pair_fst` | thm | (none) | Layer 0 |
| `Smn.SmnSystem.pair_snd` | thm | (none) | Layer 0 |
| `Smn.SmnSystem.recOn` | def | (none) | Layer 0 |
| `Smn.SmnSystem.smn` | def | (none) | Layer 0 |
| `Smn.SmnSystem.smn_spec` | thm | (none) | Layer 0 |
| `Smn.SmnSystem.snd` | def | (none) | Layer 0 |
| `Smn.smn_backward` | thm | (none) | Layer 0 |
| `Smn.smn_det` | thm | (none) | Layer 0 |
| `Smn.smn_diverges` | thm | (none) | Layer 0 |
| `Smn.smn_ext` | thm | (none) | Layer 0 |
| `Smn.smn_ext_val` | thm | (none) | Layer 0 |
| `Smn.smn_fixed_point_structure` | thm | (none) | Layer 0 |
| `Smn.smn_forward` | thm | (none) | Layer 0 |
| `Smn.smn_iterated` | thm | (none) | Layer 0 |
| `Smn.smn_total` | thm | (none) | Layer 0 |
| `Smn.smn_total.match_1_1` | def | (none) | Layer 0 |
| `StandardModelGap.BinaryModel` | induct | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.NProg` | def | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.NProg_mono` | thm | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.casesOn` | def | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.ctorIdx` | def | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.mk.inj` | thm | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.mk.injEq` | thm | propext | Layer 0 |
| `StandardModelGap.BinaryModel.mk.noConfusion` | def | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.noConfusion` | def | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.noConfusionType` | def | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.recOn` | def | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.rho` | def | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.rho_mono` | thm | (none) | Layer 0 |
| `StandardModelGap.BinaryModel.table_count` | thm | (none) | Layer 0 |
| `StandardModelGap.HasGrowthGap` | def | (none) | Layer 0 |
| `StandardModelGap.IsNonUniformForward` | def | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel` | induct | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.casesOn` | def | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.ctorIdx` | def | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.mk.inj` | thm | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.mk.injEq` | thm | propext | Layer 0 |
| `StandardModelGap.LinearBinaryModel.mk.noConfusion` | def | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.noConfusion` | def | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.noConfusionType` | def | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.recOn` | def | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.rho_coeff` | def | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.rho_const` | def | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.rho_linear` | thm | (none) | Layer 0 |
| `StandardModelGap.LinearBinaryModel.toBinaryModel` | def | (none) | Layer 0 |
| `StandardModelGap.NVal` | def | (none) | Layer 0 |
| `StandardModelGap.NVal_ge_2` | thm | (none) | Layer 0 |
| `StandardModelGap.NVal_mono` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.NVal_mono_step` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.NVal_pos` | thm | (none) | Layer 0 |
| `StandardModelGap.binary_growth_gap` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.constant_overhead_gap` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.growth_gap_all_implies_nonuniform` | thm | (none) | Layer 0 |
| `StandardModelGap.growth_gap_refutes_uniform` | thm | (none) | Layer 0 |
| `StandardModelGap.mesoProg` | def | (none) | Layer 0 |
| `StandardModelGap.mesoProg_mono` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.mesoscopicModel` | def | Quot.sound, propext | Layer 0 |
| `StandardModelGap.mesoscopicModel_coeff` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.mesoscopic_gap` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.mesoscopic_nonuniform` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.no_uniform_grading` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.semantic_capacity_lower_bound` | thm | (none) | Layer 0 |
| `StandardModelGap.semantic_exceeds_linear` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.standard_model_nonuniform` | thm | Quot.sound, propext | Layer 0 |
| `StandardModelGap.tower_exceeds_carrier` | thm | Quot.sound, propext | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema` | induct | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.N_End` | def | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.N_L` | def | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.casesOn` | def | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.ctorIdx` | def | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.growth_gap` | thm | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.growth_gap_witness` | def | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.injection_bound` | thm | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.mk.inj` | thm | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.mk.injEq` | thm | propext | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.mk.noConfusion` | def | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.noConfusion` | def | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.noConfusionType` | def | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.overhead` | def | (none) | Layer 0 |
| `ToyInstantiation.AntiCompressionSchema.recOn` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData` | induct | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.N_End` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.N_L` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.casesOn` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.ctorIdx` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.grade_overhead` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.injection_bound_from_epi` | thm | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.mk.inj` | thm | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.mk.injEq` | thm | propext | Layer 0 |
| `ToyInstantiation.GradedReflData.mk.noConfusion` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.noConfusion` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.noConfusionType` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.omega_grade_transfer` | thm | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.recOn` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.sem_grade` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.struct_grade_of_omega` | def | (none) | Layer 0 |
| `ToyInstantiation.GradedReflData.toReflData` | def | (none) | Layer 0 |
| `ToyInstantiation.HasGrowthGap` | def | (none) | Layer 0 |
| `ToyInstantiation.IsEpi` | def | (none) | Layer 0 |
| `ToyInstantiation.N_End_toy` | def | (none) | Layer 0 |
| `ToyInstantiation.N_End_toy_at_0` | thm | (none) | Layer 0 |
| `ToyInstantiation.N_End_toy_at_1` | thm | (none) | Layer 0 |
| `ToyInstantiation.N_End_toy_at_2` | thm | (none) | Layer 0 |
| `ToyInstantiation.N_End_toy_at_3` | thm | (none) | Layer 0 |
| `ToyInstantiation.N_L_toy` | def | (none) | Layer 0 |
| `ToyInstantiation.N_L_toy_at_3` | thm | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness` | induct | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.N_End` | def | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.N_L` | def | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.casesOn` | def | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.ctorIdx` | def | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.epi_consistent` | thm | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.gap_grade` | def | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.growth_gap` | thm | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.mk.inj` | thm | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.mk.injEq` | thm | propext | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.mk.noConfusion` | def | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.noConfusion` | def | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.noConfusionType` | def | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.overhead` | def | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.recOn` | def | (none) | Layer 0 |
| `ToyInstantiation.NonVacuityWitness.schema_fires` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflCat` | induct | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.Hom` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.assoc` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.casesOn` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.ccomp` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.cid` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.comp_id` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.ctorIdx` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.cur` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.cur_unc` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.id_comp` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.ihom` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.mk.noConfusion` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.noConfusion` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.noConfusionType` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.recOn` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.tensor` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.unc` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.unc_cur` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.unc_nat` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.wL` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.wL_comp` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflCat.wL_id` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflData` | induct | (none) | Layer 0 |
| `ToyInstantiation.ReflData.bwd` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflData.bwd_fwd` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflData.casesOn` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflData.ctorIdx` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflData.fwd` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflData.fwd_bwd` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflData.mk.inj` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflData.mk.injEq` | thm | propext | Layer 0 |
| `ToyInstantiation.ReflData.mk.noConfusion` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflData.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `ToyInstantiation.ReflData.noConfusion` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflData.noConfusionType` | def | (none) | Layer 0 |
| `ToyInstantiation.ReflData.recOn` | def | (none) | Layer 0 |
| `ToyInstantiation.anti_compression_false` | thm | (none) | Layer 0 |
| `ToyInstantiation.conservativity_witness` | thm | (none) | Layer 0 |
| `ToyInstantiation.gap_g1_c1` | thm | (none) | Layer 0 |
| `ToyInstantiation.gap_g2_c22` | thm | (none) | Layer 0 |
| `ToyInstantiation.gap_g2_c23` | thm | (none) | Layer 0 |
| `ToyInstantiation.gap_g2_c5` | thm | (none) | Layer 0 |
| `ToyInstantiation.gap_g3_c100` | thm | (none) | Layer 0 |
| `ToyInstantiation.gap_g3_c251` | thm | (none) | Layer 0 |
| `ToyInstantiation.gap_grades_1_to_5` | thm | (none) | Layer 0 |
| `ToyInstantiation.instReflCatUnit` | def | (none) | Layer 0 |
| `ToyInstantiation.no_gap_g0_c1` | thm | (none) | Layer 0 |
| `ToyInstantiation.no_gap_g2_c24` | thm | (none) | Layer 0 |
| `ToyInstantiation.no_growth_gap_iff_injection_ok` | thm | (none) | Layer 0 |
| `ToyInstantiation.no_growth_gap_iff_injection_ok.match_1_1` | def | (none) | Layer 0 |
| `ToyInstantiation.no_growth_gap_iff_injection_ok.match_1_3` | def | (none) | Layer 0 |
| `ToyInstantiation.nonVacuityWitness` | def | (none) | Layer 0 |
| `ToyInstantiation.selfApp` | def | (none) | Layer 0 |
| `ToyInstantiation.selfApp_unit_epi` | thm | (none) | Layer 0 |
| `ToyInstantiation.toy_growth_gap` | thm | (none) | Layer 0 |
| `ToyInstantiation.toy_has_growth_gap` | thm | (none) | Layer 0 |
| `ToyInstantiation.toy_not_regime_A` | thm | (none) | Layer 0 |
| `ToyInstantiation.toy_schema_fires` | thm | (none) | Layer 0 |
| `ToyInstantiation.toy_schema_fires_overhead_0` | thm | (none) | Layer 0 |
| `ToyInstantiation.toy_schema_fires_overhead_23` | thm | (none) | Layer 0 |
| `ToyInstantiation.trivial_is_regime_A` | thm | (none) | Layer 0 |
| `ToyInstantiation.trivial_no_growth_gap` | thm | (none) | Layer 0 |
| `ToyInstantiation.trivial_no_growth_gap.match_1_1` | def | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData` | induct | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.N_End` | def | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.N_Val` | def | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.casesOn` | def | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.ctorIdx` | def | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.mk.inj` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.mk.injEq` | thm | propext | Layer 0 |
| `WitnessAsymmetry.BLLData.mk.noConfusion` | def | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.noConfusion` | def | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.noConfusionType` | def | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.overhead` | def | (none) | Layer 0 |
| `WitnessAsymmetry.BLLData.recOn` | def | (none) | Layer 0 |
| `WitnessAsymmetry.DNE` | def | (none) | Layer 0 |
| `WitnessAsymmetry.ExcludedMiddle` | def | (none) | Layer 0 |
| `WitnessAsymmetry.HasGrowthGap` | def | (none) | Layer 0 |
| `WitnessAsymmetry.NoGrowthGap` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessAsymmetrySummary` | induct | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessAsymmetrySummary.bll_collapse_gap` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessAsymmetrySummary.casesOn` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessAsymmetrySummary.logic_collapse_em` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessAsymmetrySummary.markov_bridge` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessAsymmetrySummary.poly_collapse_peqnp` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessAsymmetrySummary.recOn` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem` | induct | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.Collapse` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.Problem` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.Valid` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.Witness` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.casesOn` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.certifiable` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.ctorIdx` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.extractable` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.mk.inj` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.mk.injEq` | thm | propext | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.mk.noConfusion` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.mk.sizeOf_spec` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.noConfusion` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.noConfusionType` | def | (none) | Layer 0 |
| `WitnessAsymmetry.WitnessSystem.recOn` | def | (none) | Layer 0 |
| `WitnessAsymmetry.anti_compression_fires` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.bllWitness` | def | (none) | Layer 0 |
| `WitnessAsymmetry.bll_collapse_eq_noGrowthGap` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.bll_collapse_iff_not_gap` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.bll_regimes_both_inhabited` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.bounded_no_collapse` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.concreteBLLData` | def | (none) | Layer 0 |
| `WitnessAsymmetry.concrete_growth_gap` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.dne_iff_em` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.dne_implies_em` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.domainBLLData` | def | (none) | Layer 0 |
| `WitnessAsymmetry.domain_collapse` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.domain_no_growth_gap` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.em_implies_dne` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.em_implies_dne.match_1_1` | def | (none) | Layer 0 |
| `WitnessAsymmetry.em_irrefutable` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.growth_gap_contradiction` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.growth_gap_contradiction.match_1_1` | def | (none) | Layer 0 |
| `WitnessAsymmetry.growth_gap_refutes_injection` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.logicWitness` | def | (none) | Layer 0 |
| `WitnessAsymmetry.logic_collapse_eq_dne` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.logic_collapse_iff_em` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.markov_enrichment` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.noGrowthGap_iff_not` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.noGrowthGap_iff_not.match_1_1` | def | (none) | Layer 0 |
| `WitnessAsymmetry.noGrowthGap_iff_not.match_1_3` | def | (none) | Layer 0 |
| `WitnessAsymmetry.polyWitness` | def | (none) | Layer 0 |
| `WitnessAsymmetry.poly_collapse_iff_peqnp` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.poly_markov_iff_p_eq_np` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.regime_dichotomy_per_grade` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.regime_dichotomy_per_grade.match_1_1` | def | (none) | Layer 0 |
| `WitnessAsymmetry.witness_asymmetry_is_universal` | thm | (none) | Layer 0 |
| `WitnessAsymmetry.witness_asymmetry_summary` | thm | (none) | Layer 0 |
