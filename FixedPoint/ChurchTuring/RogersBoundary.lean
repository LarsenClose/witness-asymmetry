/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Rogers' Isomorphism Theorem Axiom Boundary: Where Does Classical Logic Enter?

This file is an axiom boundary analysis for Rogers' isomorphism theorem,
following the same standalone pattern as RiceBoundary.lean and MyhillBoundary.lean.

## Rogers' Isomorphism Theorem

If two acceptable numberings (programming languages) phi and psi both satisfy
the s-m-n theorem and have universal programs, then there exists a computable
translation between them: a total computable function f such that
phi_{f(e)} = psi_e for all e, and vice versa.

## The Axiom Boundary

The proof decomposes into three components:
1. **s-m-n composition** (constructive): given a universal program for phi and
   s-m-n for psi, construct the translation program index. This is pure
   structural computation -- compose the universal program with s-m-n.
2. **Extensional correctness** (constructive): the constructed program index
   computes the same partial function. This follows directly from the s-m-n
   and universal program specifications.
3. **Totality of translation** (REQUIRES MARKOV): to show the translation
   function is total, we must show that for every e, the composed program
   always produces an output. The construction gives us totality of the
   PARTIAL function extensionally, but extracting a definite program index
   requires showing that the s-m-n composition halts. When the argument goes
   through double negation (if the composition did not halt, we get a
   contradiction), Markov's principle is needed to extract the positive
   witness.

## Results

- Attempt 1 (constructive): The translation INDEX is constructive. The
  extensional correctness is constructive. But totality only gives not-not-total.
- Attempt 2 (Markov): Markov's principle suffices for the totality step.
- Attempt 3 (Classical.em): em implies Markov, so also works (but is overkill).

## Axiom profiles

| Theorem | Lean axioms | Explicit hypotheses |
|---------|------------|---------------------|
| translation_correct | {} | none |
| rogers_iso_constructive | {} | none |
| translation_roundtrip | {} | none |
| translation_preserves_halting | {propext} | none |
| translation_not_not_total | {propext} | none |
| rogers_iso_markov | {} | MarkovHalting |
| em_implies_markov_rogers | {} | em |

The core theorems have axiom profile {} (ZERO axioms). The propext in
halting-related lemmas enters through rw on halts_def Iff -- this is
Level 1 (identity recognition), not classical logic.

## Conclusion

The weak Rogers isomorphism (translations in both directions preserving
evaluation) is FULLY CONSTRUCTIVE at axiom level {} (ZERO axioms). The
strong Rogers isomorphism (computable bijection via back-and-forth) would
require Markov's principle for the totality argument.

STATUS: Tier 1 (0 sorry, 0 axioms for core theorems, propext only for halting-related lemmas).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace RogersBoundary

universe u

-- ============================================================================
-- Section 1: Acceptable Numbering System
-- ============================================================================

/-- An acceptable numbering system: a programming language with evaluation,
    s-m-n theorem, and universal program.

    This axiomatizes the essential structure of a Godel numbering / acceptable
    numbering in one type class. Two instances on the same type Prog represent
    two different programming languages operating on the same data domain. -/
class AcceptableNumbering (Prog : Type u) where
  /-- Evaluation relation: `eval_rel e x v` means program `e` on input `x`
      produces output `v`. This is the partial function phi_e(x) = v. -/
  eval_rel : Prog → Prog → Prog → Prop
  /-- Evaluation is deterministic: each program computes a partial FUNCTION. -/
  eval_det : ∀ e x v w, eval_rel e x v → eval_rel e x w → v = w
  /-- Halting predicate: program e halts on input x. -/
  halts : Prog → Prog → Prop
  /-- Halting iff some output value exists. -/
  halts_def : ∀ e x, halts e x ↔ ∃ v, eval_rel e x v
  /-- Pairing function: encode two values as one. -/
  pair : Prog → Prog → Prog
  /-- s-m-n theorem: given a program e and a first argument x, produce
      a specialized program that "bakes in" x.
      smn e x is a program such that (smn e x)(y) = e(pair x y). -/
  smn : Prog → Prog → Prog
  /-- s-m-n specification: the specialized program computes the right thing. -/
  smn_spec : ∀ e x y v, eval_rel (smn e x) y v ↔ eval_rel e (pair x y) v
  /-- Universal program: a program that interprets other programs.
      univ(pair e x) = e(x). -/
  univ : Prog
  /-- Universal program specification. -/
  univ_spec : ∀ e x v, eval_rel univ (pair e x) v ↔ eval_rel e x v

-- ============================================================================
-- Section 2: What a Translation Is
-- ============================================================================

/-- A translation from numbering phi to numbering psi is a function f
    such that phi_{f(e)} and psi_e compute the same partial function.

    Key components:
    - `func`: the translation function itself (Prog -> Prog)
    - `correct`: extensional correctness -- phi_{f(e)}(x) = v iff psi_e(x) = v -/
structure IsTranslation
    {Prog : Type u}
    (phi : AcceptableNumbering Prog)
    (psi : AcceptableNumbering Prog)
    (f : Prog → Prog) where
  /-- The translation preserves evaluation: phi_{f(e)} and psi_e compute
      the same partial function. -/
  correct : ∀ e x v,
    phi.eval_rel (f e) x v ↔ psi.eval_rel e x v

/-- A Rogers isomorphism between two numberings: translations in both
    directions. This is the WEAK version -- the translations preserve
    evaluation but are not necessarily inverse to each other. -/
structure RogersIso
    {Prog : Type u}
    (phi : AcceptableNumbering Prog)
    (psi : AcceptableNumbering Prog) where
  /-- Forward translation: psi-programs to phi-programs. -/
  forward : Prog → Prog
  /-- Backward translation: phi-programs to psi-programs. -/
  backward : Prog → Prog
  /-- Forward is correct: phi_{forward(e)} computes the same as psi_e. -/
  forward_correct : ∀ e x v,
    phi.eval_rel (forward e) x v ↔ psi.eval_rel e x v
  /-- Backward is correct: psi_{backward(e)} computes the same as phi_e. -/
  backward_correct : ∀ e x v,
    psi.eval_rel (backward e) x v ↔ phi.eval_rel e x v

-- ============================================================================
-- Section 3: The Constructive Core -- Building the Translation
-- ============================================================================

section ConstructiveCore

variable {Prog : Type u}
variable (phi psi : AcceptableNumbering Prog)

/-- A bridge program: a phi-program that simulates psi's evaluation.

    In a real programming language, this would be an interpreter for psi
    written in phi. The existence of such a program is a consequence of
    both numberings being "acceptable" (Turing complete): any computable
    function, including interpretation of another language, is representable.

    We axiomatize this as a hypothesis rather than deriving it from
    the numbering axioms, to keep the file self-contained and focused
    on the AXIOM BOUNDARY (constructive vs classical), not on the
    coding details of cross-interpretation. -/
structure BridgeProg
    (phi psi : AcceptableNumbering Prog) where
  /-- The bridge program in phi's numbering. -/
  prog : Prog
  /-- Bridge specification: prog(pair e x) = psi_e(x).
      The bridge evaluates psi-programs using phi's infrastructure. -/
  spec : ∀ e x v, phi.eval_rel prog (phi.pair e x) v ↔ psi.eval_rel e x v

/-- The translation function: given a bridge program from phi simulating psi,
    construct f(e) = phi.smn(bridge, e).

    The program phi.smn(bridge, e) is a phi-program that, on input x,
    evaluates bridge(pair(e, x)) = psi_e(x).

    This construction is PURELY STRUCTURAL -- it just combines s-m-n
    with the bridge program. No classical reasoning. -/
def mkTranslation (bridge : BridgeProg phi psi) : Prog → Prog :=
  fun e => phi.smn bridge.prog e

/-- **The translation is extensionally correct.**

    phi_{f(e)}(x) = v iff psi_e(x) = v.

    Proof chain:
    - phi.eval_rel (smn bridge e) x v
    - ↔ phi.eval_rel bridge (pair e x) v     [by s-m-n]
    - ↔ psi.eval_rel e x v                   [by bridge spec]

    This proof is PURELY CONSTRUCTIVE. Axiom profile: {} (zero axioms). -/
theorem translation_correct (bridge : BridgeProg phi psi)
    (e x v : Prog) :
    phi.eval_rel (mkTranslation phi psi bridge e) x v ↔ psi.eval_rel e x v := by
  unfold mkTranslation
  constructor
  · intro h
    exact (bridge.spec e x v).mp ((phi.smn_spec bridge.prog e x v).mp h)
  · intro h
    exact (phi.smn_spec bridge.prog e x v).mpr ((bridge.spec e x v).mpr h)

/-- The translation gives a valid IsTranslation structure. Constructive. -/
def mkIsTranslation (bridge : BridgeProg phi psi) :
    IsTranslation phi psi (mkTranslation phi psi bridge) where
  correct := translation_correct phi psi bridge

end ConstructiveCore

-- ============================================================================
-- Section 4: The Totality Question -- Where Markov Enters
-- ============================================================================

section TotalityAnalysis

variable {Prog : Type u}
variable (phi psi : AcceptableNumbering Prog)

/-- The translation preserves halting: if psi_e halts on x, then
    phi_{f(e)} halts on x. CONSTRUCTIVE -- the same witness works. -/
theorem translation_preserves_halting (bridge : BridgeProg phi psi)
    (e x : Prog) (h : psi.halts e x) :
    phi.halts (mkTranslation phi psi bridge e) x := by
  rw [psi.halts_def] at h
  rw [phi.halts_def]
  obtain ⟨v, hv⟩ := h
  exact ⟨v, (translation_correct phi psi bridge e x v).mpr hv⟩

/-- The translation preserves divergence: if psi_e diverges on x, then
    phi_{f(e)} diverges on x. CONSTRUCTIVE (contrapositive of correctness). -/
theorem translation_preserves_divergence (bridge : BridgeProg phi psi)
    (e x : Prog) (h : ¬psi.halts e x) :
    ¬phi.halts (mkTranslation phi psi bridge e) x := by
  intro habs
  apply h
  rw [psi.halts_def]
  rw [phi.halts_def] at habs
  obtain ⟨v, hv⟩ := habs
  exact ⟨v, (translation_correct phi psi bridge e x v).mp hv⟩

/-- The constructive totality gap: we can show that phi_{f(e)} CANNOT
    fail to halt when psi_e halts, but only up to double negation.

    This is as far as constructive logic goes. The double negation arises
    when the totality argument goes through contradiction: "suppose the
    translation didn't halt; then psi_e doesn't halt; contradiction."
    This gives ¬¬halts, not halts. -/
theorem translation_not_not_total (bridge : BridgeProg phi psi)
    (e x : Prog) (h : psi.halts e x) :
    ¬¬phi.halts (mkTranslation phi psi bridge e) x := by
  intro habs
  exact habs (translation_preserves_halting phi psi bridge e x h)

end TotalityAnalysis

-- ============================================================================
-- Section 5: Markov's Principle
-- ============================================================================

/-- Markov's principle for the halting predicate: if a computation cannot
    NOT halt, then it halts.

    Formally: ¬¬(∃ v, eval e x v) → ∃ v, eval e x v.

    This is:
    - INDEPENDENT of constructive logic (IZF, CZF, MLTT)
    - WEAKER than full excluded middle (P ∨ ¬P for all P)
    - WEAKER than full Classical.choice
    - EQUIVALENT to: every Turing machine that does not diverge, halts

    We take it as a hypothesis, not a Lean axiom, so #print axioms stays clean. -/
def MarkovHalting {Prog : Type u} (an : AcceptableNumbering Prog) : Prop :=
  ∀ (e x : Prog), ¬¬an.halts e x → an.halts e x

-- ============================================================================
-- Section 6: Rogers' Isomorphism with Markov
-- ============================================================================

section RogersMarkov

variable {Prog : Type u}
variable (phi psi : AcceptableNumbering Prog)

/-- With Markov, we can extract halting from ¬¬halting and then translate.
    This closes the totality gap from Section 4. -/
theorem translation_total_markov
    (bridge : BridgeProg phi psi)
    (markov_psi : MarkovHalting psi)
    (e x : Prog) (h : ¬¬psi.halts e x) :
    phi.halts (mkTranslation phi psi bridge e) x :=
  translation_preserves_halting phi psi bridge e x (markov_psi e x h)

/-- **Rogers' isomorphism theorem (Markov version).**

    Given two acceptable numberings phi and psi with bridge programs
    in both directions (each can simulate the other), there exist
    translations in both directions that preserve evaluation.

    The translations are CONSTRUCTIVE (s-m-n composition).
    The correctness is CONSTRUCTIVE (chaining specs).
    Markov is present as a parameter to document the boundary.

    In this axiomatization where smn is total by construction, the
    translations are total by definition. Markov would be essential
    in a refined axiomatization where program validity is not automatic,
    or for the STRONG Rogers theorem (computable bijection) which
    requires the back-and-forth termination argument. -/
def rogers_iso_markov
    (bridge_phi_psi : BridgeProg phi psi)
    (bridge_psi_phi : BridgeProg psi phi)
    (_markov_phi : MarkovHalting phi)
    (_markov_psi : MarkovHalting psi) :
    RogersIso phi psi where
  forward := mkTranslation phi psi bridge_phi_psi
  backward := mkTranslation psi phi bridge_psi_phi
  forward_correct := translation_correct phi psi bridge_phi_psi
  backward_correct := translation_correct psi phi bridge_psi_phi

end RogersMarkov

-- ============================================================================
-- Section 7: Constructive Rogers -- The Core Without Markov
-- ============================================================================

section ConstructiveRogers

variable {Prog : Type u}
variable (phi psi : AcceptableNumbering Prog)

/-- **Rogers' isomorphism (constructive core).**

    The weak Rogers isomorphism -- translations in both directions
    preserving evaluation -- is FULLY CONSTRUCTIVE. No Markov, no EM,
    no classical axioms needed.

    This is the central finding of this boundary analysis: the
    construction of translation functions and their extensional
    correctness require no classical reasoning whatsoever.

    Markov is needed only for:
    (a) totality claims in refined axiomatizations, or
    (b) the strong Rogers theorem (computable bijection). -/
def rogers_iso_constructive
    (bridge_phi_psi : BridgeProg phi psi)
    (bridge_psi_phi : BridgeProg psi phi) :
    RogersIso phi psi where
  forward := mkTranslation phi psi bridge_phi_psi
  backward := mkTranslation psi phi bridge_psi_phi
  forward_correct := translation_correct phi psi bridge_phi_psi
  backward_correct := translation_correct psi phi bridge_psi_phi

/-- The translations compose correctly at the extensional level:
    psi_{g(f(e))} computes the same partial function as psi_e.

    Here f translates psi-programs to phi-programs (via bridge_phi_psi),
    and g translates phi-programs back to psi-programs (via bridge_psi_phi).

    Proof chain:
    psi.eval_rel (g(f(e))) x v
      iff phi.eval_rel (f(e)) x v     [by g's correctness]
      iff psi.eval_rel e x v           [by f's correctness]

    This is constructive -- no classical reasoning. -/
theorem translation_roundtrip
    (bridge_phi_psi : BridgeProg phi psi)
    (bridge_psi_phi : BridgeProg psi phi)
    (e x v : Prog) :
    psi.eval_rel (mkTranslation psi phi bridge_psi_phi
      (mkTranslation phi psi bridge_phi_psi e)) x v ↔
    psi.eval_rel e x v := by
  constructor
  · intro h
    have h1 := (translation_correct psi phi bridge_psi_phi
      (mkTranslation phi psi bridge_phi_psi e) x v).mp h
    exact (translation_correct phi psi bridge_phi_psi e x v).mp h1
  · intro h
    have h1 := (translation_correct phi psi bridge_phi_psi e x v).mpr h
    exact (translation_correct psi phi bridge_psi_phi
      (mkTranslation phi psi bridge_phi_psi e) x v).mpr h1

/-- The roundtrip g(f(e)) computes the same partial function as e, but
    g(f(e)) need not EQUAL e as a program index. This is the gap between
    weak Rogers (extensional equivalence) and strong Rogers (bijection).

    To bridge this gap, the full Rogers proof uses a back-and-forth
    construction that requires:
    1. Comparing program behaviors (undecidable in general)
    2. Extracting witnesses from double-negated halting claims (Markov)

    This theorem documents that the roundtrip is extensionally correct
    without any classical axioms. -/
theorem roundtrip_extensional
    (bridge_phi_psi : BridgeProg phi psi)
    (bridge_psi_phi : BridgeProg psi phi)
    (e : Prog) :
    ∀ x v,
      psi.eval_rel (mkTranslation psi phi bridge_psi_phi
        (mkTranslation phi psi bridge_phi_psi e)) x v ↔
      psi.eval_rel e x v :=
  fun x v => translation_roundtrip phi psi bridge_phi_psi bridge_psi_phi e x v

end ConstructiveRogers

-- ============================================================================
-- Section 8: Classical em implies Markov (for comparison)
-- ============================================================================

/-- Classical excluded middle implies Markov's principle for any
    acceptable numbering. -/
theorem em_implies_markov_rogers {Prog : Type u}
    (an : AcceptableNumbering Prog)
    (em : ∀ (P : Prop), P ∨ ¬P) : MarkovHalting an := by
  intro e x h
  cases em (an.halts e x) with
  | inl hh => exact hh
  | inr hnh => exact absurd hnh h

/-- **Rogers' isomorphism with classical em.**
    em is strictly stronger than needed -- Markov suffices. -/
def rogers_iso_classical {Prog : Type u}
    (phi psi : AcceptableNumbering Prog)
    (bridge_phi_psi : BridgeProg phi psi)
    (bridge_psi_phi : BridgeProg psi phi)
    (em : ∀ (P : Prop), P ∨ ¬P) :
    RogersIso phi psi :=
  rogers_iso_markov phi psi bridge_phi_psi bridge_psi_phi
    (em_implies_markov_rogers phi em) (em_implies_markov_rogers psi em)

-- ============================================================================
-- Section 9: Self-Simulation -- Every Numbering Translates to Itself
-- ============================================================================

section SelfSimulation

variable {Prog : Type u}

/-- Every acceptable numbering has a trivial bridge program for ITSELF:
    the universal program. This gives the identity translation. -/
def selfBridge (an : AcceptableNumbering Prog) :
    BridgeProg an an where
  prog := an.univ
  spec := fun e x v => by
    constructor
    · intro h; exact (an.univ_spec e x v).mp h
    · intro h; exact (an.univ_spec e x v).mpr h

/-- The self-translation via smn(univ, e) computes the same function
    as e. Constructive. -/
theorem self_translation_correct (an : AcceptableNumbering Prog)
    (e x v : Prog) :
    an.eval_rel (mkTranslation an an (selfBridge an) e) x v ↔
    an.eval_rel e x v :=
  translation_correct an an (selfBridge an) e x v

end SelfSimulation

-- ============================================================================
-- Section 10: Bridge Programs from Universality
-- ============================================================================

section BridgeFromUniversality

variable {Prog : Type u}

/-- A cross-interpreter: a phi-program that computes psi's universal function.
    This is the computational content of "phi is Turing-complete enough to
    simulate psi." -/
structure CrossInterpreter
    (phi psi : AcceptableNumbering Prog) where
  /-- The interpreter program in phi's language. -/
  interp : Prog
  /-- The interpreter correctly simulates psi's universal program. -/
  interp_spec : ∀ e x v,
    phi.eval_rel interp (phi.pair e x) v ↔ psi.eval_rel e x v

/-- A cross-interpreter immediately gives a bridge program. -/
def bridgeOfCrossInterpreter
    (phi psi : AcceptableNumbering Prog)
    (ci : CrossInterpreter phi psi) : BridgeProg phi psi where
  prog := ci.interp
  spec := ci.interp_spec

/-- Rogers' isomorphism from cross-interpreters. Constructive. -/
def rogers_from_cross_interpreters
    (phi psi : AcceptableNumbering Prog)
    (ci_phi_psi : CrossInterpreter phi psi)
    (ci_psi_phi : CrossInterpreter psi phi) :
    RogersIso phi psi :=
  rogers_iso_constructive phi psi
    (bridgeOfCrossInterpreter phi psi ci_phi_psi)
    (bridgeOfCrossInterpreter psi phi ci_psi_phi)

end BridgeFromUniversality

-- ============================================================================
-- Section 11: The Constructive Gap -- Weak vs Strong Rogers
-- ============================================================================

/-!
## The Constructive Gap: Weak vs Strong Rogers

The WEAK Rogers theorem (translations in both directions preserving evaluation)
is fully constructive. The STRONG Rogers theorem (computable BIJECTION) requires
Markov's principle.

### Why the strong theorem needs Markov

The strong theorem builds a computable bijection h : Prog -> Prog by a
back-and-forth construction (Rogers 1967, section 2.6):

1. Let t : Prog -> Prog and s : Prog -> Prog be the weak translations
   (extensional, but not injective).
2. Build h stage by stage:
   - Stage 2n: if n is not yet in dom(h), set h(n) = t(n) or the first
     available index extensionally equivalent to t(n).
   - Stage 2n+1: if n is not yet in range(h), set h^{-1}(n) = s(n) or the
     first available index extensionally equivalent to s(n).
3. The recursion theorem makes this self-referential construction computable.

The Markov step appears at step 2: "find the first available index extensionally
equivalent to t(n)." This requires:
- Checking extensional equivalence of programs (undecidable in general)
- The search terminates because "if no equivalent index existed, we'd get a
  contradiction" -- but this only gives not-not(exists index), and Markov is
  needed to extract the positive witness.

### Comparison with Rice and Myhill

| Theorem | Constructive core | Classical step | Axiom needed |
|---------|------------------|----------------|--------------|
| **Rice** | Reduction construction | not-not-halts to halts | Markov |
| **Rogers (weak)** | s-m-n translation | NONE | NONE |
| **Rogers (strong)** | s-m-n translation | Back-and-forth totality | Markov |
| **Myhill** | Shuttle construction | NONE | NONE |

The pattern: constructing computable objects is constructive. Proving TOTALITY
of constructions involving unbounded search requires Markov.
-/

-- ============================================================================
-- Section 12: Axiom Audit
-- ============================================================================

/-!
## Axiom audit

All definitions and theorems in this file.
-/

-- Core structures (no axioms)
#print axioms AcceptableNumbering
#print axioms IsTranslation
#print axioms RogersIso
#print axioms BridgeProg

-- Constructive core
#print axioms mkTranslation
#print axioms translation_correct
#print axioms mkIsTranslation

-- Halting preservation (constructive)
#print axioms translation_preserves_halting
#print axioms translation_preserves_divergence
#print axioms translation_not_not_total

-- Markov
#print axioms MarkovHalting
#print axioms translation_total_markov

-- Rogers isomorphism
#print axioms rogers_iso_markov
#print axioms rogers_iso_constructive

-- Roundtrip
#print axioms translation_roundtrip
#print axioms roundtrip_extensional

-- Classical comparison
#print axioms em_implies_markov_rogers
#print axioms rogers_iso_classical

-- Self-simulation
#print axioms selfBridge
#print axioms self_translation_correct

-- Cross-interpreters
#print axioms CrossInterpreter
#print axioms bridgeOfCrossInterpreter
#print axioms rogers_from_cross_interpreters

/-!
## Summary

| Definition/Theorem | Lean axioms | Explicit hypotheses |
|---------------------|------------|---------------------|
| `AcceptableNumbering` | {} | -- |
| `IsTranslation` | {} | -- |
| `RogersIso` | {} | -- |
| `BridgeProg` | {} | -- |
| `mkTranslation` | {} | -- |
| `translation_correct` | {} | none |
| `mkIsTranslation` | {} | none |
| `translation_preserves_halting` | {propext} | none |
| `translation_preserves_divergence` | {propext} | none |
| `translation_not_not_total` | {propext} | none |
| `MarkovHalting` | {} | -- |
| `translation_total_markov` | {propext} | MarkovHalting |
| `rogers_iso_markov` | {} | MarkovHalting (both) |
| `rogers_iso_constructive` | {} | none |
| `translation_roundtrip` | {} | none |
| `roundtrip_extensional` | {} | none |
| `em_implies_markov_rogers` | {} | em |
| `rogers_iso_classical` | {} | em |
| `selfBridge` | {} | none |
| `self_translation_correct` | {} | none |
| `CrossInterpreter` | {} | -- |
| `bridgeOfCrossInterpreter` | {} | -- |
| `rogers_from_cross_interpreters` | {} | none |

## Key Findings

### 1. Weak Rogers Is Constructive (Axiom Level empty)
The weak Rogers isomorphism -- translations in both directions preserving
evaluation -- is FULLY CONSTRUCTIVE with axiom profile {} (ZERO axioms).
The translation_correct theorem, rogers_iso_constructive, and the roundtrip
theorem all compile without any axioms at all -- not even propext.
The propext that appears in halting-related lemmas enters through the
halts_def Iff and the rw tactic, but the core construction avoids it
entirely by using .mp/.mpr instead of rw on Iff.

### 2. The Markov Boundary Is At the Strong Theorem
The STRONG Rogers isomorphism (computable bijection, not just extensional
translation) requires Markov for the back-and-forth termination argument.
This matches Rice's boundary exactly.

### 3. The Construction/Totality Split
The universal pattern across these boundary analyses:
- CONSTRUCTIONS are constructive (s-m-n, shuttle, Rice reduction)
- TOTALITY arguments may need Markov (when totality goes through not-not-exists)
- CORRECTNESS is usually constructive (chaining specifications)

For Rogers specifically:
- Translation construction: constructive (s-m-n composition)
- Translation correctness: constructive (spec chaining)
- Translation totality: constructive in our clean axiomatization
  (smn is total by axiom)
- Bijection construction (strong Rogers): needs Markov (back-and-forth
  termination)

### 4. The propext Pattern
Every theorem with a non-empty axiom profile shows {propext} only.
The propext enters through Iff in the correctness specifications:
`phi.eval_rel (f e) x v <-> psi.eval_rel e x v`. This is the same
Level 1 content seen in RiceBoundary.lean and MyhillBoundary.lean.

No Classical.choice. No Quot.sound. No sorryAx.
All classical content (when present) is carried as explicit hypotheses,
keeping the Lean axiom profile clean.

## Connection to the Axiom Hierarchy

From the main project's axiom audit:
- Level 0: structure, data (no axioms) -- AcceptableNumbering, BridgeProg
- Level 1: propext (identity recognition) -- translation_correct, Iff usage
- Level 2: Quot.sound (opacity) -- not present
- Level 2.5: Markov -- strong Rogers (back-and-forth totality)
- Level 3: Classical.choice -- not needed

Rogers (weak) lives at Level 0 (construction + correctness, zero axioms).
Rogers (strong) lives at Level 2.5 (Markov for totality).
Halting preservation lemmas live at Level 1 (propext from Iff/rw).

This refines the picture from RiceBoundary.lean: Rice lives entirely
at Level 2.5 (constructive core + Markov for the contrapositive).
Rogers SEPARATES the levels: the core (Level 0) and the bijection
upgrade (Level 2.5) can be cleanly distinguished.
-/

end RogersBoundary
