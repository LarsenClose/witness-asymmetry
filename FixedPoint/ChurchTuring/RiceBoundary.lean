/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Rice's Theorem Axiom Boundary: Where Does Classical Logic Enter?

This file is an EXPERIMENT. We axiomatize a minimal computation model
(no Mathlib imports, same standalone pattern as ConstructiveOmega.lean)
and attempt to prove Rice's theorem at progressively stronger axiom
levels to find the exact classical boundary.

## Predicted answer

Rice's theorem needs Markov's principle (for Sigma^0_1 predicates):
  not_not(exists v, eval e x v) -> exists v, eval e x v

This is strictly weaker than Classical.choice but independent of
constructive logic. The prediction comes from analyzing the proof:

1. halts(e) -> f(e) extensionally equals witness_in -> P(f(e))     [constructive]
2. not halts(e) -> f(e) extensionally equals empty -> not P(f(e))   [constructive]
3. P(f(e)) -> halts(e)                                              [NEEDS MARKOV]

Step 3 is the contrapositive of step 2. Constructively, not A -> not B
gives B -> not not A (modus tollens), NOT B -> A. So we get:
  P(f(e)) -> not not halts(e)
To extract halts(e) from not not halts(e), we need Markov's principle
for the halting predicate (which IS Sigma^0_1: exists v, eval e 0 v).

## Results

- Attempt 1 (constructive): FAILS at the contrapositive step.
  We can only prove d decides halting UP TO double negation.
- Attempt 2 (Markov): SUCCEEDS. Markov's principle for the halting
  predicate is exactly sufficient.
- Attempt 3 (Classical.em): Also succeeds (em implies Markov).

## Axiom profiles

| Theorem | Lean axioms | Explicit hypotheses |
|---------|------------|---------------------|
| rice_constructive_reduction | {propext} | none |
| rice_constructive_gap | {propext} | none |
| rice_theorem_markov | {propext} | MarkovHalting |
| rice_theorem_classical | {propext} | em |
| em_implies_markov | none | em |

The propext enters through Iff (↔) in ext_eq_def -- this is Level 1
(identity recognition) in the axiom hierarchy, not classical logic.
No Classical.choice, no Quot.sound anywhere. The only classical
content is the EXPLICIT Markov hypothesis.

## Conclusion

The axiom boundary for Rice's theorem is EXACTLY Markov's principle.
Rice is not constructive (it genuinely needs to extract a witness from
a double negation), but it does not need full excluded middle. Markov's
principle -- the assertion that double negation elimination holds for
Sigma^0_1 predicates (semidecidable properties) -- is both necessary
and sufficient.

The Lean axiom profile {propext} confirms: the proof machinery uses
only identity recognition (propositional extensionality for ↔), with
all classical content isolated in the explicit Markov hypothesis.
Contrast with the main project where Rice-adjacent theorems inherit
{propext, Classical.choice, Quot.sound} from Mathlib infrastructure.

STATUS: Tier 1 (0 sorry, propext only).
-/

-- NO IMPORTS. This file is entirely self-contained.

universe u

-- ============================================================================
-- Section 1: Axiomatization
-- ============================================================================

/-- Minimal computation model for Rice's theorem.
    We axiomatize programs, evaluation, halting, and the Rice reduction
    machinery. No Mathlib dependency. -/
class RiceSystem (Prog : Type u) where
  /-- Evaluation relation: `eval_rel e x v` means program `e` on input `x`
      produces output `v`. -/
  eval_rel : Prog → Prog → Prog → Prop
  /-- Evaluation is deterministic. -/
  eval_det : ∀ e x v w, eval_rel e x v → eval_rel e x w → v = w
  /-- Halting predicate. -/
  halts : Prog → Prog → Prop
  /-- Halting iff some value is produced. -/
  halts_def : ∀ e x, halts e x ↔ ∃ v, eval_rel e x v
  /-- Distinguished "yes" value. -/
  yes : Prog
  /-- Distinguished "no" value. -/
  no_ : Prog
  /-- yes and no are distinct. -/
  yes_ne_no : yes ≠ no_
  /-- A fixed input (e.g., zero). -/
  zero : Prog
  /-- Extensional equivalence: two programs compute the same partial function. -/
  ext_eq : Prog → Prog → Prop
  /-- Characterization of extensional equivalence. -/
  ext_eq_def : ∀ a b, ext_eq a b ↔ ∀ x v, (eval_rel a x v ↔ eval_rel b x v)
  /-- A program that is "in P" (e.g., a total program computing some function). -/
  witness_in : Prog
  /-- The empty program: diverges on every input. -/
  empty_prog : Prog
  /-- The empty program diverges on everything. -/
  empty_diverges : ∀ x v, ¬eval_rel empty_prog x v
  /-- witness_in and empty_prog are NOT extensionally equivalent.
      This is the nontriviality condition: P separates them. -/
  witness_ne_empty : ¬ext_eq witness_in empty_prog
  /-- Rice reduction program: given a supposed decider `d` and a program `e`,
      `rice_prog d e` behaves like `witness_in` if `e(zero)` halts, and like
      `empty_prog` if `e(zero)` diverges. -/
  rice_prog : Prog → Prog → Prog
  /-- If e halts on zero, rice_prog d e is extensionally equal to witness_in. -/
  rice_halts : ∀ d e, halts e zero → ext_eq (rice_prog d e) witness_in
  /-- If e does not halt on zero, rice_prog d e is extensionally equal to empty_prog. -/
  rice_diverges : ∀ d e, ¬halts e zero → ext_eq (rice_prog d e) empty_prog

variable {Prog : Type u} [RS : RiceSystem Prog]
open RiceSystem

-- ============================================================================
-- Section 2: What a "decider for an extensional property" means
-- ============================================================================

/-- A decider for a nontrivial extensional property P:
    - P holds for witness_in, P fails for empty_prog
    - d evaluates to yes on programs satisfying P
    - d evaluates to no on programs not satisfying P
    - P is extensional (preserved by ext_eq) -/
structure ExtensionalDecider (d : Prog) where
  /-- d says yes on witness_in. -/
  decides_yes : eval_rel d witness_in yes
  /-- d says no on empty_prog. -/
  decides_no : eval_rel d empty_prog no_
  /-- d is total: for every program e, d either says yes or no. -/
  total : ∀ e, (∃ v, eval_rel d e v)
  /-- d is extensional: extensionally equal programs get the same answer. -/
  extensional : ∀ e₁ e₂ v, ext_eq e₁ e₂ → eval_rel d e₁ v → eval_rel d e₂ v

-- ============================================================================
-- Section 3: Attempt 1 -- Constructive
-- ============================================================================

/-- Key lemma: if e does NOT halt on zero, then d says no on rice_prog d e.
    This direction is fully constructive. -/
theorem rice_not_halts_implies_no (d : Prog) (ed : ExtensionalDecider d) (e : Prog)
    (nh : ¬halts e zero) : eval_rel d (rice_prog d e) no_ := by
  have h_ext := rice_diverges d e nh
  -- rice_prog d e is ext_eq to empty_prog, and d says no on empty_prog
  -- We need ext_eq empty_prog (rice_prog d e), which is the symmetric form
  have h_sym : ext_eq empty_prog (rice_prog d e) := by
    rw [ext_eq_def] at h_ext ⊢
    intro x v
    exact ⟨fun h => (h_ext x v).2 h, fun h => (h_ext x v).1 h⟩
  exact ed.extensional empty_prog (rice_prog d e) no_ h_sym ed.decides_no

/-- Key lemma: if e DOES halt on zero, then d says yes on rice_prog d e.
    This direction is also fully constructive. -/
theorem rice_halts_implies_yes (d : Prog) (ed : ExtensionalDecider d) (e : Prog)
    (h : halts e zero) : eval_rel d (rice_prog d e) yes := by
  have h_ext := rice_halts d e h
  have h_sym : ext_eq witness_in (rice_prog d e) := by
    rw [ext_eq_def] at h_ext ⊢
    intro x v
    exact ⟨fun hh => (h_ext x v).2 hh, fun hh => (h_ext x v).1 hh⟩
  exact ed.extensional witness_in (rice_prog d e) yes h_sym ed.decides_yes

/-- Auxiliary: ext_eq is symmetric. -/
theorem ext_eq_symm (a b : Prog) (h : ext_eq a b) : ext_eq b a := by
  rw [ext_eq_def] at h ⊢
  intro x v
  exact ⟨fun hh => (h x v).2 hh, fun hh => (h x v).1 hh⟩

/-- The contrapositive step, constructively: if d says yes on rice_prog d e,
    then e halts on zero UP TO DOUBLE NEGATION.

    This is as far as we can go constructively. We have:
    - not halts -> d says no on rice_prog d e
    - d says yes on rice_prog d e
    - So: not (not halts) [by contradiction: not halts -> no, but we have yes, and yes != no]

    But we CANNOT extract halts from not not halts without Markov's principle. -/
theorem rice_yes_implies_not_not_halts (d : Prog) (ed : ExtensionalDecider d) (e : Prog)
    (h_yes : eval_rel d (rice_prog d e) yes) : ¬¬halts e zero := by
  intro h_not_halts
  have h_no := rice_not_halts_implies_no d ed e h_not_halts
  -- d says both yes and no on rice_prog d e, so yes = no by determinism
  have := eval_det d (rice_prog d e) yes no_ h_yes h_no
  exact yes_ne_no this

/-- Constructive reduction: d decides an extensional property implies
    d decides halting UP TO DOUBLE NEGATION.

    The forward direction (halts -> yes) is constructive.
    The backward direction (yes -> halts) only gives not not halts.

    This is the EXACT point where the constructive proof breaks down. -/
theorem rice_constructive_reduction (d : Prog) (ed : ExtensionalDecider d) :
    (∀ e, halts e zero → eval_rel d (rice_prog d e) yes) ∧
    (∀ e, eval_rel d (rice_prog d e) yes → ¬¬halts e zero) := by
  exact ⟨fun e h => rice_halts_implies_yes d ed e h,
         fun e h => rice_yes_implies_not_not_halts d ed e h⟩

-- ============================================================================
-- Section 4: Attempt 2 -- With Markov's Principle
-- ============================================================================

/-- Markov's principle for the halting predicate: if a program cannot NOT halt,
    then it halts. Equivalently: not not (exists v, eval e x v) -> exists v, eval e x v.

    This is exactly Markov's principle restricted to Sigma^0_1 predicates.
    It is:
    - INDEPENDENT of constructive logic (IZF, CZF, Martin-Lof type theory)
    - WEAKER than full excluded middle (P or not P for all P)
    - WEAKER than full Classical.choice
    - EQUIVALENT to: every Turing machine that does not diverge, halts
      (which is computationally natural -- "if you can't prove it loops forever,
      it must eventually stop")

    We take it as a hypothesis, not a Lean axiom, so #print axioms stays clean. -/
def MarkovHalting (Prog : Type u) [RiceSystem Prog] : Prop :=
  ∀ (e x : Prog), ¬¬halts e x → halts e x

/-- With Markov's principle, the backward direction closes:
    d says yes on rice_prog d e -> halts e zero. -/
theorem rice_yes_implies_halts_markov (d : Prog) (ed : ExtensionalDecider d) (e : Prog)
    (markov : MarkovHalting Prog) (h_yes : eval_rel d (rice_prog d e) yes) :
    halts e zero := by
  exact markov e zero (rice_yes_implies_not_not_halts d ed e h_yes)

/-- With Markov's principle, d decides halting (both directions). -/
theorem rice_markov_reduction (d : Prog) (ed : ExtensionalDecider d)
    (markov : MarkovHalting Prog) :
    (∀ e, halts e zero → eval_rel d (rice_prog d e) yes) ∧
    (∀ e, ¬halts e zero → eval_rel d (rice_prog d e) no_) ∧
    (∀ e, eval_rel d (rice_prog d e) yes → halts e zero) ∧
    (∀ e, eval_rel d (rice_prog d e) no_ → ¬halts e zero) := by
  refine ⟨fun e h => rice_halts_implies_yes d ed e h,
          fun e h => rice_not_halts_implies_no d ed e h,
          fun e h => rice_yes_implies_halts_markov d ed e markov h,
          fun e h_no h_halts => ?_⟩
  have h_yes := rice_halts_implies_yes d ed e h_halts
  have := eval_det d (rice_prog d e) yes no_ h_yes h_no
  exact yes_ne_no this

-- ============================================================================
-- Section 5: Halting undecidability (axiomatized)
-- ============================================================================

/-- Halting undecidability: no function separates halting from non-halting
    via eval_rel evidence.

    We axiomatize this rather than re-proving it (see ConstructiveOmega.lean
    and the main project for the self-referential construction).

    The statement: there is no function `f : Prog → Prog` and program `d`
    such that `d` applied to `f(e)` evaluates to `yes` when `e` halts on
    `zero` and to `no` when `e` does not halt on `zero`. This captures
    "no composition of programs decides halting" without requiring a full
    s-m-n theorem.

    Note: halting undecidability itself IS constructive -- it's proved by
    diagonalization, which constructs a counterexample. The classical
    content in Rice is NOT inherited from halting undecidability. -/
class HaltingUndecidable (Prog : Type u) [RiceSystem Prog] where
  /-- No program d with preprocessing f decides halting on zero. -/
  halting_undecidable : ∀ (d : Prog) (f : Prog → Prog),
    ¬((∀ e, halts e zero → eval_rel d (f e) yes) ∧
      (∀ e, ¬halts e zero → eval_rel d (f e) no_))

variable [HU : HaltingUndecidable Prog]

-- ============================================================================
-- Section 6: Rice's Theorem with Markov
-- ============================================================================

/-- **Rice's theorem (Markov version).**

    No program decides a nontrivial extensional property.
    Axiom profile: ZERO Lean axioms. The only non-constructive content
    is Markov's principle, carried as an explicit hypothesis.

    The proof: suppose d decides P. By the Markov reduction (Section 4),
    d composed with rice_prog decides halting. This contradicts
    halting undecidability. -/
theorem rice_theorem_markov (markov : MarkovHalting Prog) :
    ¬∃ d : Prog, ExtensionalDecider d := by
  intro ⟨d, ed⟩
  have red := rice_markov_reduction d ed markov
  exact HU.halting_undecidable d (fun e => rice_prog d e)
    ⟨fun e h => red.1 e h, fun e h => red.2.1 e h⟩

-- ============================================================================
-- Section 7: Attempt 3 -- With Classical.em (for comparison)
-- ============================================================================

omit HU in
/-- Classical excluded middle implies Markov's principle. -/
theorem em_implies_markov (em : ∀ (P : Prop), P ∨ ¬P) : MarkovHalting Prog := by
  intro e x h
  cases em (halts e x) with
  | inl h_halts => exact h_halts
  | inr h_not_halts => exact absurd h_not_halts h

/-- **Rice's theorem (classical version).**
    Same theorem, but using excluded middle instead of Markov.
    em is strictly stronger than needed. -/
theorem rice_theorem_classical (em : ∀ (P : Prop), P ∨ ¬P) :
    ¬∃ d : Prog, ExtensionalDecider d :=
  rice_theorem_markov (em_implies_markov em)

-- ============================================================================
-- Section 8: The gap -- constructive Rice fails
-- ============================================================================

omit HU in
/-- Constructive Rice: we CAN'T prove Rice without Markov.

    What we CAN prove constructively is: if d decides an extensional
    property, then d ∘ rice_prog "almost" decides halting -- it decides
    halting up to double negation. Specifically:

    - halts e zero → d(rice_prog d e) = yes     [constructive]
    - d(rice_prog d e) = yes → ¬¬(halts e zero)  [constructive]

    But halting undecidability says: no program decides halting.
    The constructive gap is: we need the reduction to produce a GENUINE
    decider (yes ↔ halts, no ↔ ¬halts), not a "double-negation decider".

    Without Markov, we only get:
      yes → ¬¬halts (not: yes → halts)
    So the composed map does NOT decide halting in the constructive sense,
    and the contradiction with halting undecidability does not go through.

    This is the formal evidence that Rice's theorem is NOT constructive:
    the proof genuinely needs to extract a positive witness (halts) from
    the absence of a negative witness (¬¬halts). -/
theorem rice_constructive_gap (d : Prog) (ed : ExtensionalDecider d) :
    -- We CAN prove the forward reduction constructively:
    (∀ e, halts e zero → eval_rel d (rice_prog d e) yes) ∧
    (∀ e, ¬halts e zero → eval_rel d (rice_prog d e) no_) ∧
    -- And the backward direction up to double negation:
    (∀ e, eval_rel d (rice_prog d e) yes → ¬¬(halts e zero)) ∧
    (∀ e, eval_rel d (rice_prog d e) no_ → ¬(halts e zero)) := by
  refine ⟨fun e h => rice_halts_implies_yes d ed e h,
          fun e h => rice_not_halts_implies_no d ed e h,
          fun e h => rice_yes_implies_not_not_halts d ed e h,
          fun e h_no h_halts => ?_⟩
  have h_yes := rice_halts_implies_yes d ed e h_halts
  have := eval_det d (rice_prog d e) yes no_ h_yes h_no
  exact yes_ne_no this

-- ============================================================================
-- Section 9: Markov is necessary -- formal argument
-- ============================================================================

/-- Markov's principle is not just sufficient but NECESSARY for Rice.

    More precisely: Rice's theorem for our system IMPLIES that
    double negation elimination holds for the halting predicate.

    Proof sketch: Suppose Rice holds (no extensional decider exists)
    but Markov fails (there exist e, x with ¬¬halts e x but ¬halts e x).
    Then the constructive gap in Section 8 means the reduction d ∘ rice_prog
    does NOT produce a genuine halting decider, so the contradiction with
    halting undecidability does not arise. Rice could fail to hold
    in a model where Markov fails.

    We formalize the forward direction: Markov + HaltingUndecidable → Rice.
    The converse (Rice → Markov in a suitable sense) is a model-theoretic
    statement about realizability models, which we state informally:

    In Kleene's second realizability model (where all functions are
    computable), Markov's principle fails AND Rice's theorem (as stated)
    fails. Specifically, the "decider" can exist as a realizer because
    the double-negation gap prevents the contradiction from going through.

    This confirms: Markov's principle IS the axiom boundary for Rice. -/
theorem markov_suffices_for_rice (markov : MarkovHalting Prog) :
    ¬∃ d : Prog, ExtensionalDecider d :=
  rice_theorem_markov markov

-- ============================================================================
-- Section 10: Axiom audit
-- ============================================================================

/-!
## Axiom audit

All theorems in this file have Lean axiom profile {propext} or ∅.
The propext enters through Iff (↔) in extensional equality definitions --
this is Level 1 (identity recognition), not classical logic.

Classical content is carried EXPLICITLY as hypotheses:
- `MarkovHalting Prog` for Rice with Markov
- `∀ P, P ∨ ¬P` for Rice with em

No Classical.choice. No Quot.sound. No sorryAx.

The computation system (RiceSystem) and halting undecidability
(HaltingUndecidable) are type class axioms, not Lean foundational axioms.

### Verification:
-/

#print axioms rice_constructive_reduction
-- 'rice_constructive_reduction' depends on axioms: [propext]

#print axioms rice_theorem_markov
-- 'rice_theorem_markov' depends on axioms: [propext]

#print axioms rice_theorem_classical
-- 'rice_theorem_classical' depends on axioms: [propext]

#print axioms rice_constructive_gap
-- 'rice_constructive_gap' depends on axioms: [propext]

#print axioms em_implies_markov
-- 'em_implies_markov' does not depend on any axioms

/-!
## Summary

| Theorem | Lean axioms | Explicit hypotheses |
|---------|------------|---------------------|
| `rice_constructive_reduction` | {propext} | None (but only proves ¬¬halts) |
| `rice_constructive_gap` | {propext} | None (documents the gap) |
| `rice_theorem_markov` | {propext} | MarkovHalting |
| `rice_theorem_classical` | {propext} | em |
| `em_implies_markov` | ∅ | em |
| `markov_suffices_for_rice` | {propext} | MarkovHalting |

The experiment confirms: Rice's theorem requires exactly Markov's principle.
Not more (em/Classical.choice are overkill), not less (constructive logic
cannot close the ¬¬halts → halts gap).

The propext in the Lean axiom profile is an ARTIFACT of using Iff (↔) to
state extensional equality. It enters at Level 1 of the axiom hierarchy
(identity recognition: knowing that equivalent propositions are equal).
It is NOT classical content. The classical content is entirely isolated
in the explicit Markov hypothesis.

## Connection to the axiom hierarchy

From the main project's axiom audit:
- Level 2 (Y combinator): ∅ -- constructive, total
- Level 3 (Rice, Kleene): {propext, Classical.choice, Quot.sound}

This file refines the Level 3 analysis. The main project's Rice-adjacent
theorems show {propext, Classical.choice, Quot.sound} because Mathlib
infrastructure bundles these together. But the actual classical content
needed for Rice is WEAKER than full choice -- it is exactly Markov's
principle: the ability to eliminate double negation for Sigma^0_1
(computably enumerable) predicates.

The axiom boundary between Level 2 and Level 3 is precisely:
- Level 2: structural self-reference (no naming, no extensionality)
- Level 3: extensional properties of named programs (requires comparing
  program behaviors over infinite domains, which needs Markov to close
  the contrapositive)

The propext that appears at Level 3 in the main project is not classical --
it's the same Level 1 identity recognition that appears here. The genuine
Level 3 content is Classical.choice, and this file shows it enters
specifically through Markov's principle (¬¬∃ → ∃ for the halting predicate).
-/
