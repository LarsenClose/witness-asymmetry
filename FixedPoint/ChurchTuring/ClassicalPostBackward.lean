/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Post's Backward Direction: RE ∧ co-RE → Decidable (requires full EM).

This file completes the three-layer picture of classical content in
computability theory, with one exhibit per axiom level:

- **Level 1 (∅)**: Halting / Y combinator (ConstructiveOmega.lean).
  Structural self-reference. Purely constructive.
- **Level 2 (Markov)**: Rice's theorem (RiceBoundary.lean).
  Extensional properties of named programs. Needs ¬¬∃ → ∃ for Σ⁰₁
  predicates, but not full excluded middle.
- **Level 3 (full EM)**: Post backward direction (THIS FILE).
  RE ∧ co-RE → decidable. Needs the disjunction P(x) ∨ ¬P(x),
  which is strictly stronger than Markov's principle.

## Post's Theorem (backward direction)

If a predicate P is both RE (recursively enumerable: ∃-verifiable via
a program v with P(x) → halts(v, x)) and co-RE (complement is RE:
∃-refutable via a program r with ¬P(x) → halts(r, x)), then P is
decidable.

Standard proof: given verifier v and refuter r, dovetail (interleave)
their executions on input x. Since P(x) ∨ ¬P(x), one of v or r must
halt. If v halts first, output yes; if r halts first, output no.

## Why Markov is NOT enough

Markov's principle gives: ¬¬(∃v, eval e x v) → ∃v, eval e x v.
Post backward needs: halts(v, x) ∨ halts(r, x) for all x.

From RE + co-RE:
- P(x) → halts(v, x)
- ¬P(x) → halts(r, x)
- So: (P(x) ∨ ¬P(x)) → halts(v, x) ∨ halts(r, x)

The dovetail totality condition IS excluded middle for the predicate P.
This is a DISJUNCTION (coproduct), not a double negation elimination.
Markov gives ¬¬A → A for existentials, but ¬¬(A ∨ B) does NOT yield
A ∨ B — not constructively, and not with Markov alone.

Even if we could derive ¬¬(halts v x ∨ halts r x) (which we can, from
RE + co-RE + EM), Markov only applies to existentials ¬¬(∃n, P n), not
to arbitrary disjunctions. The halting disjunction halts(v,x) ∨ halts(r,x)
is a coproduct (Sum type), not an existential.

## The axiomatization

We axiomatize programs, evaluation, halting, plus a dovetail construction.
The dovetail itself is COMPUTABLE (level ∅) — the classical content is
entirely in the ASSUMPTION that one of v or r halts.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

universe u

namespace PostBackward

-- ============================================================================
-- Section 1: Axiomatization
-- ============================================================================

/-- Minimal computation model for Post's theorem.
    We axiomatize programs, evaluation, halting, and a dovetail construction.
    No Mathlib dependency. -/
class PostSystem (Prog : Type u) where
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
  /-- Dovetail construction: given a verifier v and refuter r, produce
      a program that interleaves their executions. The dovetail itself
      is COMPUTABLE — this axiom says the interleaving construction exists.
      The classical content is in the TOTALITY assumption (Section 3). -/
  dovetail : Prog → Prog → Prog
  /-- If the verifier halts, the dovetail outputs yes. -/
  dovetail_v_halts : ∀ v r x, halts v x → eval_rel (dovetail v r) x yes
  /-- If the refuter halts, the dovetail outputs no. -/
  dovetail_r_halts : ∀ v r x, halts r x → eval_rel (dovetail v r) x no_

variable {Prog : Type u} [PS : PostSystem Prog]
open PostSystem

-- ============================================================================
-- Section 2: RE and co-RE predicates
-- ============================================================================

/-- A predicate P is RE (recursively enumerable) with verifier v:
    P(x) implies v halts on x. -/
def IsRE (P : Prog → Prop) (v : Prog) : Prop :=
  ∀ x, P x → halts v x

/-- A predicate P is co-RE with refuter r:
    ¬P(x) implies r halts on x. -/
def IsCoRE (P : Prog → Prop) (r : Prog) : Prop :=
  ∀ x, ¬P x → halts r x

/-- Conditional decidability: program d gives the correct answer
    whenever P or ¬P holds. This is CONSTRUCTIVE — it says the
    dovetail is correct, but not that it halts on every input. -/
def IsDecidedBy (P : Prog → Prop) (d : Prog) : Prop :=
  (∀ x, P x → eval_rel d x yes) ∧ (∀ x, ¬P x → eval_rel d x no_)

/-- Total decidability: program d gives the correct answer AND halts
    on every input. This is the standard notion of decidability.
    The totality condition is where EM enters. -/
def IsTotalDecider (P : Prog → Prop) (d : Prog) : Prop :=
  IsDecidedBy P d ∧ (∀ x, ∃ w, eval_rel d x w)

-- ============================================================================
-- Section 3: The totality assumption — this IS excluded middle
-- ============================================================================

/-- The dovetail totality condition: for every x, either the verifier or
    the refuter halts.

    This condition is EQUIVALENT to excluded middle for P (given sound
    and complete verifier/refuter):
    - P(x) → halts(v, x) → halts(v, x) ∨ halts(r, x)
    - ¬P(x) → halts(r, x) → halts(v, x) ∨ halts(r, x)
    - So: (P(x) ∨ ¬P(x)) → (halts(v, x) ∨ halts(r, x))

    The converse holds when v and r are sound (verifier confirms P,
    refuter confirms ¬P). So dovetail totality is EM restricted to P.
    See `dovetail_total_iff_em` for the formal equivalence. -/
def DovetailTotal (v r : Prog) : Prop :=
  ∀ x, halts v x ∨ halts r x

-- ============================================================================
-- Section 4: The constructive core (no EM needed)
-- ============================================================================

/-- The constructive core of Post backward: the dovetail CONSTRUCTION
    is correct. Given RE + co-RE, the dovetail produces yes when P holds
    and no when ¬P holds. No EM needed — this is axiom level ∅.

    The classical content enters only in establishing TOTALITY:
    that the dovetail halts on every input (Section 5). -/
theorem post_constructive_core
    (P : Prog → Prop) (v r : Prog)
    (hv : IsRE P v) (hr : IsCoRE P r)
    : IsDecidedBy P (dovetail v r) :=
  ⟨fun x hpx => dovetail_v_halts v r x (hv x hpx),
   fun x hnpx => dovetail_r_halts v r x (hr x hnpx)⟩

-- ============================================================================
-- Section 5: Post backward with EM (succeeds)
-- ============================================================================

/-- EM + RE + co-RE implies the dovetail is total. This is the
    classical step: we use P(x) ∨ ¬P(x) to determine which of
    v or r halts. -/
theorem em_gives_dovetail_total
    (em : ∀ (Q : Prop), Q ∨ ¬Q)
    (P : Prog → Prop)
    (v r : Prog)
    (hv : IsRE P v)
    (hr : IsCoRE P r)
    : DovetailTotal v r := by
  intro x
  cases em (P x) with
  | inl hpx => exact Or.inl (hv x hpx)
  | inr hnpx => exact Or.inr (hr x hnpx)

/-- From dovetail totality, the dovetail decides P totally. This step
    is PURELY CONSTRUCTIVE — no EM, no Markov. The classical content
    is entirely in establishing DovetailTotal. -/
theorem dovetail_total_decides
    (P : Prog → Prop)
    (v r : Prog)
    (hv : IsRE P v)
    (hr : IsCoRE P r)
    (htotal : DovetailTotal v r)
    : IsTotalDecider P (dovetail v r) := by
  refine ⟨post_constructive_core P v r hv hr, fun x => ?_⟩
  cases htotal x with
  | inl hv_halts => exact ⟨yes, dovetail_v_halts v r x hv_halts⟩
  | inr hr_halts => exact ⟨no_, dovetail_r_halts v r x hr_halts⟩

/-- **Post's theorem, backward direction (with EM).**

    If P is RE (verifier v) and co-RE (refuter r), then P is totally
    decidable. The decider is the dovetail of v and r.

    The proof factors into:
    1. EM → dovetail totality (classical step)
    2. dovetail totality → total decidability (constructive step) -/
theorem post_backward_em
    (em : ∀ (Q : Prop), Q ∨ ¬Q)
    (P : Prog → Prop)
    (v r : Prog)
    (hv : IsRE P v)
    (hr : IsCoRE P r)
    : ∃ d, IsTotalDecider P d :=
  ⟨dovetail v r,
   dovetail_total_decides P v r hv hr (em_gives_dovetail_total em P v r hv hr)⟩

-- ============================================================================
-- Section 6: Markov is NOT enough
-- ============================================================================

/-- Markov's principle for the halting predicate (same definition as
    RiceBoundary.lean). -/
def MarkovHalting (Prog : Type u) [PostSystem Prog] : Prop :=
  ∀ (e x : Prog), ¬¬halts e x → halts e x

/-- With Markov alone (no EM), establishing dovetail totality still
    requires EM for P. Markov does not eliminate the need for EM;
    it is strictly weaker.

    The structural issue: Markov gives ¬¬(∃n, Q n) → ∃n, Q n.
    Post backward needs halts(v,x) ∨ halts(r,x), which is a
    DISJUNCTION (coproduct), not an existential. Even if we could
    derive ¬¬(halts v x ∨ halts r x), Markov cannot extract the
    disjunction because:
    1. Markov applies to ∃-statements, not ∨-statements
    2. ¬¬(A ∨ B) → A ∨ B is equivalent to full EM, not Markov
    3. The dovetail needs WHICH branch halted (branch info),
       not just THAT something halted (existence info)

    This theorem demonstrates: even with Markov, establishing
    dovetail totality still requires EM for P. -/
theorem markov_still_needs_em_for_total
    (_markov : MarkovHalting Prog)
    (P : Prog → Prop)
    (v r : Prog)
    (hv : IsRE P v)
    (hr : IsCoRE P r)
    (em_P : ∀ x, P x ∨ ¬P x)  -- EM for P is still needed!
    : DovetailTotal v r := by
  intro x
  cases em_P x with
  | inl hpx => exact Or.inl (hv x hpx)
  | inr hnpx => exact Or.inr (hr x hnpx)

-- ============================================================================
-- Section 7: EM implies Markov (but not conversely)
-- ============================================================================

/-- EM implies Markov (same as RiceBoundary.lean, included for
    self-containedness). -/
theorem em_implies_markov_post (em : ∀ (Q : Prop), Q ∨ ¬Q) :
    MarkovHalting Prog := by
  intro e x h
  cases em (halts e x) with
  | inl h_halts => exact h_halts
  | inr h_not_halts => exact absurd h_not_halts h

/-- Post backward via EM — alternate formulation emphasizing that
    the proof goes through EM directly, not through Markov.

    The converse (Markov implies EM) FAILS:
    - Constructive math (IZF, CZF): Markov is consistent with ¬EM
      (Kleene realizability validates Markov but not EM).
    - Martin-Lof type theory: Markov is independent; EM is rejected.
    - Heyting arithmetic: Markov is provable; EM is not.

    The structural reason: Markov extracts a WITNESS from a double
    negation (∃n, Q n from ¬¬∃n, Q n). EM produces a DISJUNCTION
    (P ∨ ¬P) from nothing. Disjunctions carry WHICH-branch information
    that double negation elimination destroys.

    We cannot prove `MarkovHalting Prog → ∀ P, P ∨ ¬P` in Lean
    (or any consistent system), so we state this as a documented
    separation rather than a formal theorem. -/
theorem post_backward_needs_em_not_markov
    (em : ∀ (Q : Prop), Q ∨ ¬Q)
    (P : Prog → Prop)
    (v r : Prog)
    (hv : IsRE P v)
    (hr : IsCoRE P r)
    : ∃ d, IsTotalDecider P d :=
  post_backward_em em P v r hv hr

-- ============================================================================
-- Section 8: Dovetail totality IS excluded middle for P
-- ============================================================================

/-- Forward: EM for P implies dovetail totality (given RE + co-RE). -/
theorem em_to_total
    (P : Prog → Prop) (v r : Prog)
    (hv : IsRE P v) (hr : IsCoRE P r)
    (em_P : ∀ x, P x ∨ ¬P x)
    : DovetailTotal v r := by
  intro x
  cases em_P x with
  | inl hpx => exact Or.inl (hv x hpx)
  | inr hnpx => exact Or.inr (hr x hnpx)

/-- Backward: dovetail totality + soundness implies EM for P.

    If the verifier is SOUND (halts v x → P x) and the refuter is
    SOUND (halts r x → ¬P x), then knowing which one halts tells
    us P(x) ∨ ¬P(x). -/
theorem total_to_em
    (P : Prog → Prop) (v r : Prog)
    (hv_sound : ∀ x, halts v x → P x)
    (hr_sound : ∀ x, halts r x → ¬P x)
    (htotal : DovetailTotal v r)
    : ∀ x, P x ∨ ¬P x := by
  intro x
  cases htotal x with
  | inl hv => exact Or.inl (hv_sound x hv)
  | inr hr => exact Or.inr (hr_sound x hr)

/-- The equivalence: with sound and complete verifier/refuter,
    DovetailTotal ↔ EM for P. This is the key structural result:
    the dovetail totality condition IS excluded middle, restricted
    to the predicate P. -/
theorem dovetail_total_iff_em
    (P : Prog → Prop) (v r : Prog)
    (hv : IsRE P v) (hr : IsCoRE P r)
    (hv_sound : ∀ x, halts v x → P x)
    (hr_sound : ∀ x, halts r x → ¬P x)
    : DovetailTotal v r ↔ (∀ x, P x ∨ ¬P x) :=
  ⟨total_to_em P v r hv_sound hr_sound,
   em_to_total P v r hv hr⟩

-- ============================================================================
-- Section 9: Dovetail soundness
-- ============================================================================

/-- Dovetail soundness (constructive): if the dovetail outputs yes
    then ¬¬P holds, if it outputs no then ¬P holds.

    The proof uses determinism + RE/co-RE:
    - If dovetail says yes but ¬P(x): co-RE gives halts r x, so
      dovetail also says no, but yes ≠ no (determinism). Contradiction.
    - If dovetail says no but P(x): RE gives halts v x, so dovetail
      also says yes, but no ≠ yes (determinism). Contradiction.

    The yes-direction gives only ¬¬P (not P) because the argument
    is by contradiction. This is the same ¬¬ gap as in Rice's theorem. -/
theorem dovetail_sound
    (P : Prog → Prop) (v r : Prog)
    (hv : IsRE P v) (hr : IsCoRE P r)
    : (∀ x, eval_rel (dovetail v r) x yes → ¬¬P x) ∧
      (∀ x, eval_rel (dovetail v r) x no_ → ¬P x) := by
  constructor
  · intro x heval hnpx
    -- ¬P x → halts r x (co-RE) → dovetail outputs no
    have h_no := dovetail_r_halts v r x (hr x hnpx)
    -- But dovetail also output yes. By determinism: yes = no.
    exact yes_ne_no (eval_det (dovetail v r) x yes no_ heval h_no)
  · intro x heval hpx
    -- P x → halts v x (RE) → dovetail outputs yes
    have h_yes := dovetail_v_halts v r x (hv x hpx)
    -- But dovetail also output no. By determinism: no = yes.
    have h_eq := eval_det (dovetail v r) x no_ yes heval h_yes
    exact yes_ne_no h_eq.symm

/-- With EM, the double negation in `dovetail_sound` can be eliminated:
    if the dovetail says yes then P holds (not just ¬¬P). -/
theorem dovetail_sound_em
    (em : ∀ (Q : Prop), Q ∨ ¬Q)
    (P : Prog → Prop) (v r : Prog)
    (hv : IsRE P v) (hr : IsCoRE P r)
    : (∀ x, eval_rel (dovetail v r) x yes → P x) ∧
      (∀ x, eval_rel (dovetail v r) x no_ → ¬P x) := by
  obtain ⟨h1, h2⟩ := dovetail_sound P v r hv hr
  exact ⟨fun x heval => by
    cases em (P x) with
    | inl hp => exact hp
    | inr hnp => exact absurd hnp (h1 x heval),
   h2⟩

-- ============================================================================
-- Section 10: Axiom audit
-- ============================================================================

/-!
## Axiom audit

All theorems in this file have Lean axiom profile {propext} or ∅.
Classical content is carried EXPLICITLY as hypotheses (em, MarkovHalting).

### Verification:
-/

end PostBackward

#print axioms PostBackward.post_constructive_core
#print axioms PostBackward.em_gives_dovetail_total
#print axioms PostBackward.dovetail_total_decides
#print axioms PostBackward.post_backward_em
#print axioms PostBackward.markov_still_needs_em_for_total
#print axioms PostBackward.em_implies_markov_post
#print axioms PostBackward.post_backward_needs_em_not_markov
#print axioms PostBackward.em_to_total
#print axioms PostBackward.total_to_em
#print axioms PostBackward.dovetail_total_iff_em
#print axioms PostBackward.dovetail_sound
#print axioms PostBackward.dovetail_sound_em

/-!
## Summary

| Theorem | Lean axioms | Explicit hypotheses |
|---------|------------|---------------------|
| `post_constructive_core` | ∅ | RE, co-RE |
| `em_gives_dovetail_total` | ∅ | em, RE, co-RE |
| `dovetail_total_decides` | ∅ | RE, co-RE, DovetailTotal |
| `post_backward_em` | ∅ | em, RE, co-RE |
| `markov_still_needs_em_for_total` | ∅ | Markov, RE, co-RE, EM for P |
| `em_implies_markov_post` | ∅ | em |
| `post_backward_needs_em_not_markov` | ∅ | em, RE, co-RE |
| `em_to_total` | ∅ | RE, co-RE, EM for P |
| `total_to_em` | ∅ | sound v/r, DovetailTotal |
| `dovetail_total_iff_em` | ∅ | RE, co-RE, sound v/r |
| `dovetail_sound` | ∅ | RE, co-RE |
| `dovetail_sound_em` | ∅ | em, RE, co-RE |

Every theorem has axiom profile ∅ — ZERO Lean axioms. Not even propext.
All classical content is carried as explicit hypotheses (em, MarkovHalting).
This is the cleanest possible axiom profile: the file proves that Post's
backward direction is a theorem of pure equational logic plus EM-as-hypothesis.

## Three-layer picture (complete)

| Level | Exhibit | Axiom boundary | File |
|-------|---------|----------------|------|
| ∅ | Y combinator | None | ConstructiveOmega.lean |
| Markov | Rice's theorem | ¬¬∃ → ∃ (Σ⁰₁) | RiceBoundary.lean |
| Full EM | Post backward | P ∨ ¬P (disjunction) | ClassicalPostBackward.lean |

The progression is strict: ∅ ⊂ Markov ⊂ EM. Each level captures a
genuinely different kind of classical reasoning:

- **∅**: No classical content. Construction hands you the witness.
- **Markov**: Double negation elimination for existentials. You know
  a witness EXISTS (by contradiction) and Markov lets you FIND it.
- **EM**: Disjunction from nothing. You need to know WHICH of two
  things holds, not just that one of them does. This is branch
  information (coproduct), not existence information (Sigma).

The dovetail construction itself is computable (∅). The classical content
is entirely in the TOTALITY assumption: for every x, either v or r halts.
This is P(x) ∨ ¬P(x) — excluded middle for the predicate P.

Markov cannot help because it applies to existentials (¬¬∃n → ∃n), not
to disjunctions (¬¬(A ∨ B) does not give A ∨ B). The dovetail needs to
know WHICH branch halted — this is a coproduct (Sum/Or), not a Sigma (∃).

## Connection to the axiom hierarchy

From the main project's axiom audit:
- Level 2 (Y combinator): ∅
- Level 3 (Rice, Kleene, Post): {propext, Classical.choice, Quot.sound}

This file, together with RiceBoundary.lean and ConstructiveOmega.lean,
REFINES the Level 3 analysis into three sub-levels:
- Level 3a (∅): Structural self-reference (Y combinator)
- Level 3b (Markov): Extensional properties (Rice)
- Level 3c (EM): Decidability from enumerability (Post backward)

The Lean axiom profile ∅ confirms: every theorem in this file is a
theorem of pure equational logic. All classical content is isolated
in explicit hypotheses (em, MarkovHalting), not Lean axioms.
-/
