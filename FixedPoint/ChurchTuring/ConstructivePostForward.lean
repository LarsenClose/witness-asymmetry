/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Post's Forward Direction: Decidable → RE ∧ co-RE (purely constructive).

If a predicate P has a total decider d (a program that halts on every input,
outputting `yes` when P holds and `no` when ¬P holds), then:

1. P is RE: there exists a verifier v that halts on x whenever P(x).
2. P is co-RE: there exists a refuter r that halts on x whenever ¬P(x).

Construction:
- The verifier `filter_yes d`: run d(x); if the result is `yes`, halt with `yes`;
  if the result is `no`, diverge.
- The refuter `filter_no d`: run d(x); if the result is `no`, halt with `yes`;
  if the result is `yes`, diverge.

Both are computable constructions from d. No case analysis on P is needed —
d is total, so it always produces a value, and the filter routes on that value.

This direction is predicted to have axiom profile ∅ (purely constructive),
since the construction is entirely computational with no disjunction or
double-negation elimination required.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

universe u

namespace PostForward

-- ============================================================================
-- Section 1: Axiomatization
-- ============================================================================

/-- Minimal computation model for Post's forward direction.
    We axiomatize programs, evaluation, halting, plus filter constructions
    that route on the output of a decider. No Mathlib dependency. -/
class PostForwardSystem (Prog : Type u) where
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
  /-- Filter-yes construction: given a decider d, produce a program that
      runs d and halts (with output yes) iff d outputs yes.
      If d outputs no, the filter diverges. -/
  filter_yes : Prog → Prog
  /-- If d outputs yes on x, then filter_yes d halts with yes on x. -/
  filter_yes_spec : ∀ d x, eval_rel d x yes → eval_rel (filter_yes d) x yes
  /-- If d outputs no on x, then filter_yes d diverges on x. -/
  filter_yes_no : ∀ d x, eval_rel d x no_ → ∀ v, ¬eval_rel (filter_yes d) x v
  /-- Filter-no construction: given a decider d, produce a program that
      runs d and halts (with output yes) iff d outputs no.
      If d outputs yes, the filter diverges. -/
  filter_no : Prog → Prog
  /-- If d outputs no on x, then filter_no d halts with yes on x. -/
  filter_no_spec : ∀ d x, eval_rel d x no_ → eval_rel (filter_no d) x yes
  /-- If d outputs yes on x, then filter_no d diverges on x. -/
  filter_no_yes : ∀ d x, eval_rel d x yes → ∀ v, ¬eval_rel (filter_no d) x v

variable {Prog : Type u} [PFS : PostForwardSystem Prog]
open PostForwardSystem

-- ============================================================================
-- Section 2: Decider, RE, and co-RE definitions
-- ============================================================================

/-- A decider for P: a total program that outputs yes on P-inputs
    and no on non-P-inputs. -/
structure IsDecider (d : Prog) (P : Prog → Prop) : Prop where
  /-- The decider halts on every input. -/
  total : ∀ x, ∃ v, eval_rel d x v
  /-- On P-inputs, the decider outputs yes. -/
  correct_yes : ∀ x, P x → eval_rel d x yes
  /-- On non-P-inputs, the decider outputs no. -/
  correct_no : ∀ x, ¬P x → eval_rel d x no_

/-- A predicate P is RE (recursively enumerable) with verifier v:
    P(x) implies v halts on x. -/
def IsRE (P : Prog → Prop) (v : Prog) : Prop :=
  ∀ x, P x → halts v x

/-- A predicate P is co-RE with refuter r:
    ¬P(x) implies r halts on x. -/
def IsCoRE (P : Prog → Prop) (r : Prog) : Prop :=
  ∀ x, ¬P x → halts r x

-- ============================================================================
-- Section 3: Post's forward direction (purely constructive)
-- ============================================================================

/-- The verifier construction: filter_yes d is RE for P.

    Proof: Given P(x), the decider d outputs yes on x (by correct_yes).
    Then filter_yes_spec gives eval_rel (filter_yes d) x yes,
    and halts_def gives halts (filter_yes d) x. -/
theorem filter_yes_is_re (d : Prog) (P : Prog → Prop) (hd : IsDecider d P) :
    IsRE P (filter_yes d) := by
  intro x hpx
  exact Iff.mpr (halts_def (filter_yes d) x) ⟨yes, filter_yes_spec d x (hd.correct_yes x hpx)⟩

/-- The refuter construction: filter_no d is co-RE for P.

    Proof: Given ¬P(x), the decider d outputs no on x (by correct_no).
    Then filter_no_spec gives eval_rel (filter_no d) x yes,
    and halts_def gives halts (filter_no d) x. -/
theorem filter_no_is_core (d : Prog) (P : Prog → Prop) (hd : IsDecider d P) :
    IsCoRE P (filter_no d) := by
  intro x hnpx
  exact Iff.mpr (halts_def (filter_no d) x) ⟨yes, filter_no_spec d x (hd.correct_no x hnpx)⟩

/-- **Post's theorem, forward direction.**

    If P is decidable (has a total decider d), then P is both RE and co-RE.
    The RE verifier is `filter_yes d` and the co-RE refuter is `filter_no d`.

    This is purely constructive: no excluded middle, no Markov, no propext.
    The construction simply routes on the decider's output. -/
theorem post_forward (d : Prog) (P : Prog → Prop) (hd : IsDecider d P) :
    (∃ v, IsRE P v) ∧ (∃ r, IsCoRE P r) :=
  ⟨⟨filter_yes d, filter_yes_is_re d P hd⟩,
   ⟨filter_no d, filter_no_is_core d P hd⟩⟩

-- ============================================================================
-- Section 4: Axiom audit
-- ============================================================================

/-!
## Axiom audit

All theorems predicted to have axiom profile ∅ (no Lean axioms at all).
-/

end PostForward

#print axioms PostForward.filter_yes_is_re
#print axioms PostForward.filter_no_is_core
#print axioms PostForward.post_forward

/-!
## Summary

| Theorem | Lean axioms | Content |
|---------|------------|---------|
| `filter_yes_is_re` | ∅ | filter_yes d is RE for P |
| `filter_no_is_core` | ∅ | filter_no d is co-RE for P |
| `post_forward` | ∅ | Decidable → RE ∧ co-RE |

Prediction confirmed: Post's forward direction is purely constructive.
The construction routes on the decider's deterministic output — no case
analysis on P itself is needed, so no excluded middle enters.

This complements ClassicalPostBackward.lean (Post backward: RE ∧ co-RE → decidable),
which requires full EM as an explicit hypothesis. Together they give the full
Post's theorem with the axiom boundary precisely identified:

- **Forward (this file)**: ∅ — purely constructive
- **Backward (ClassicalPostBackward.lean)**: EM — requires P(x) ∨ ¬P(x) for
  dovetail totality
-/
