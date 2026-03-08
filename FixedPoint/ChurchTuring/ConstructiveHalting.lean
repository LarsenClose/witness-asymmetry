/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Constructive Halting Undecidability: the halting problem at axiom level empty.

This file proves the undecidability of the halting problem (halting_undecidable)
using ZERO axioms -- not propext, not Quot.sound, not Classical.choice.
The proof is entirely constructive.

## Why this is constructive

The standard diagonalization proof of halting undecidability is often presented
with a case split ("either p halts or it doesn't"), which looks classical.
But the actual argument needs no excluded middle:

1. Assume d decides halting (hypothesis for contradiction -- negation introduction,
   which is constructive).
2. Construct the diagonal program p that runs d on itself and does the opposite.
3. Prove NOT halts(p, p): if p halted, d would say "yes", triggering p to diverge.
   This is pure negation introduction -- constructive.
4. Prove halts(p, p) CONSTRUCTIVELY: since NOT halts(p, p), the decider d must say
   "no". But then p's construction says: when d says "no", produce the value `yes`.
   We have an EXPLICIT WITNESS (the value `yes`), so halts(p, p) holds constructively.
5. Contradiction: NOT halts(p, p) and halts(p, p).

The key insight is step 4. The totality and determinism of the supposed decider d
gives us a computable witness -- we never need excluded middle to determine whether
p halts. The decider's own answer tells us exactly what p does.

## Connection to the axiom hierarchy

This complements ConstructiveOmega.lean (Y combinator at axiom level empty):

- **Level 2** (self-reference, Y combinator): axiom profile empty. Constructive.
- **Level 3** (halting undecidability): ALSO axiom profile empty. Constructive.

The limitative content (undecidability) is constructive because it is a NEGATIVE
result: no total decider exists. Negation introduction is constructive. What
requires Classical.choice in the main project is the POSITIVE content: building
the naming layer (extensional equality over infinite domains). The halting theorem
itself, stripped to its diagonal core, is purely constructive.

## The axiomatization

We axiomatize a minimal model of computation:
- Programs, relational evaluation, determinism
- Two distinguished output values (yes/no) that are distinct
- A halting predicate defined as existence of an evaluation result
- Pairing (to encode two-argument queries)
- Diagonal program construction (the closure property that makes
  the language expressive enough for self-reference)

No universe polymorphism, no Mathlib, no imports of any kind.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

universe u

/-- Minimal computational vocabulary for the halting theorem.

    This axiomatizes the properties of a programming language that are
    needed for the diagonal argument: deterministic evaluation, two
    distinguishable output values, pairing, and the ability to construct
    a program that inspects its own decider's output and does the opposite.

    These properties hold of any Turing-complete language with a pairing
    function and a universal evaluator. -/
class DecidabilitySystem (Prog : Type u) where
  /-- Relational evaluation: `eval_rel e x v` means program `e` on input `x`
      produces value `v`. -/
  eval_rel : Prog → Prog → Prog → Prop
  /-- Evaluation is deterministic. -/
  eval_det : ∀ e x v w, eval_rel e x v → eval_rel e x w → v = w
  /-- Distinguished "yes" output. -/
  yes : Prog
  /-- Distinguished "no" output. -/
  no : Prog
  /-- The two outputs are distinct. -/
  yes_ne_no : yes ≠ no
  /-- Halting predicate: `halts e x` means `e` produces some value on `x`. -/
  halts : Prog → Prog → Prop
  /-- Halting is equivalent to existence of an evaluation result. -/
  halts_def : ∀ e x, halts e x ↔ ∃ v, eval_rel e x v
  /-- Pairing: encode two programs as one input. -/
  pair : Prog → Prog → Prog
  /-- Diagonal program construction. Given a supposed decider `d`, produce
      a program `diag_prog d` with the following behavior:
      - If d says "no" (the diagonal program doesn't halt on itself),
        then the diagonal program halts and produces `yes`.
      - If d says "yes" (the diagonal program halts on itself),
        then the diagonal program diverges on itself.
      This is the self-referential closure property: the language can express
      "run d on my own code, then do the opposite". -/
  diag_prog : Prog → Prog
  /-- When the decider says "no", the diagonal program halts with value `yes`. -/
  diag_halts : ∀ d, eval_rel d (pair (diag_prog d) (diag_prog d)) no →
    eval_rel (diag_prog d) (diag_prog d) yes
  /-- When the decider says "yes", the diagonal program diverges completely. -/
  diag_diverges : ∀ d, eval_rel d (pair (diag_prog d) (diag_prog d)) yes →
    ∀ v, ¬eval_rel (diag_prog d) (diag_prog d) v

variable {Prog : Type u} [DecidabilitySystem Prog]
open DecidabilitySystem

/-- A halting decider is a total program that correctly classifies halting:
    it evaluates to `yes` on halting inputs and `no` on non-halting inputs. -/
def IsHaltingDecider (d : Prog) : Prop :=
  (∀ e x, halts e x → eval_rel d (pair e x) yes) ∧
  (∀ e x, ¬halts e x → eval_rel d (pair e x) no)

/-- **Halting undecidability at axiom level empty.**

    No program decides the halting problem. The proof is entirely constructive:

    Given a supposed decider `d`, we construct the diagonal program `p = diag_prog d`
    and derive a contradiction in two steps, neither of which uses excluded middle:

    **Step 1 (negation introduction):** Prove `NOT halts(p, p)`.
    If `halts(p, p)` held, then `d` would evaluate to `yes` on `(p, p)`.
    But `diag_diverges` says that when `d` says `yes`, `p` produces no value
    on itself -- contradicting `halts(p, p)`.

    **Step 2 (witness construction):** Prove `halts(p, p)` with an explicit witness.
    From `NOT halts(p, p)`, the decider `d` must evaluate to `no` on `(p, p)`.
    Then `diag_halts` says `p` evaluates to `yes` on itself.
    So `halts(p, p)` holds with witness `yes`. No case split. No excluded middle.

    **Axiom profile: empty.** No propext, no Quot.sound, no Classical.choice. -/
theorem halting_undecidable :
    ¬∃ d : Prog, IsHaltingDecider d := by
  intro ⟨d, h_yes, h_no⟩
  -- The diagonal program: "run d on myself, do the opposite"
  let p := diag_prog d
  -- Step 1: Prove ¬halts(p, p) by negation introduction (constructive).
  -- Assume halts(p, p). Then d says "yes" on (p, p).
  -- But diag_diverges says p diverges when d says "yes".
  -- This contradicts the evaluation witness from halts(p, p).
  have not_halts : ¬halts p p := by
    intro hh
    obtain ⟨v, hv⟩ := (halts_def p p).mp hh
    have hd : eval_rel d (pair p p) yes :=
      h_yes p p ((halts_def p p).mpr ⟨v, hv⟩)
    exact diag_diverges d hd v hv
  -- Step 2: Prove halts(p, p) with an explicit witness (constructive).
  -- From ¬halts(p, p), the decider d says "no" on (p, p).
  -- Then diag_halts gives us: eval_rel p p yes.
  -- The witness is `yes` — no excluded middle needed.
  have does_halt : halts p p := by
    have hd : eval_rel d (pair p p) no := h_no p p not_halts
    exact (halts_def p p).mpr ⟨yes, diag_halts d hd⟩
  -- Contradiction: ¬halts(p, p) ∧ halts(p, p).
  exact not_halts does_halt

-- Verify: axiom profile must be [] (no axioms).
#print axioms halting_undecidable
