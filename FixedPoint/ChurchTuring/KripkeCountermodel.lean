/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Kripke Countermodel: where Diaconescu breaks.

A two-world Kripke model showing exactly where excluded middle fails
and exactly which step of Diaconescu's proof breaks when truth is
world-relative.

## The two-world Kripke frame

Two worlds w₀ ≤ w₁ with the trivial preorder. Propositions are monotone
predicates on worlds: if P holds at w₀ then P holds at w₁. This is the
simplest non-degenerate Kripke frame — one step of information growth.

## Why EM fails

The proposition P_undet = ⟨False, True, False.elim⟩ is the canonical
"undetermined" proposition: it becomes true at w₁ but is not yet true at w₀.

Kripke negation at w₀ requires refutation at ALL accessible worlds (both w₀
and w₁). So ¬_K P_undet at w₀ requires ¬True, which is absurd. Neither P
nor ¬_K P holds at w₀. EM fails.

## Where Diaconescu breaks

Diaconescu's proof defines pred_U(b) = (b = true ∨ P) and pred_V(b) =
(b = false ∨ P), then uses P → pred_U = pred_V (via propext + funext).

In the Kripke model, when P holds at a world, pred_U and pred_V agree
AT THAT WORLD — both become trivially True. But Diaconescu needs global
equality: pred_U = pred_V as functions on ALL worlds simultaneously.

The failure is concrete: at w₀ (where P is False), pred_U(true) = True
but pred_V(true) = False. The predicates disagree globally even though
they agree locally wherever P holds.

The gap between local and global IS the axiom boundary. In classical
logic (with choice + propext), local truth propagates to global equality.
In constructive logic (which the Kripke model validates), it does not.
Diaconescu's proof requires this propagation at exactly one step:
  P → pred_U = pred_V (as global function equality)
and this step is invalid constructively.

## Axiom profile

Target: ∅ for all declarations. The model is CONSTRUCTED, not asserted.
No propext, no choice, no Quot.sound. Pure construction.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace KripkeCountermodel

-- ============================================================================
-- Section 1: The two-world Kripke frame
-- ============================================================================

/-- A Kripke proposition over the two-world frame {w₀ ≤ w₁}.

A proposition has a truth value at each world, subject to monotonicity:
if it holds at w₀, it holds at w₁. This captures "information only grows"
— once something is true, it stays true in all future/accessible worlds. -/
structure KProp where
  /-- Truth value at the base world w₀. -/
  at_w₀ : Prop
  /-- Truth value at the extended world w₁. -/
  at_w₁ : Prop
  /-- Monotonicity: truth persists along the accessibility relation w₀ ≤ w₁. -/
  mono : at_w₀ → at_w₁

-- ============================================================================
-- Section 2: Kripke connectives
-- ============================================================================

/-- Kripke negation.

This is NOT pointwise negation. At w₀, ¬_K P requires P to be false at ALL
worlds accessible from w₀ (both w₀ and w₁). At w₁, it only requires P to
be false at w₁ (the only world accessible from w₁).

This is the crucial difference from classical negation. Pointwise negation
(¬P(w₀) alone) would give EM trivially since ¬False = True. Kripke negation
captures "P is refuted" — meaning P will NEVER become true, not just that
it is not yet true. -/
def KProp.neg (p : KProp) : KProp where
  at_w₀ := ¬p.at_w₀ ∧ ¬p.at_w₁
  at_w₁ := ¬p.at_w₁
  mono := fun ⟨_, h⟩ => h

/-- Kripke disjunction: pointwise, with monotonicity inherited. -/
def KProp.disj (p q : KProp) : KProp where
  at_w₀ := p.at_w₀ ∨ q.at_w₀
  at_w₁ := p.at_w₁ ∨ q.at_w₁
  mono := fun h => h.elim (fun hp => Or.inl (p.mono hp)) (fun hq => Or.inr (q.mono hq))

/-- Kripke implication.

At w₀, P →_K Q requires the implication to hold at ALL accessible worlds
(both w₀ and w₁). At w₁, it only needs to hold at w₁. This captures
"the implication is established" — it will hold in all futures. -/
def KProp.imp (p q : KProp) : KProp where
  at_w₀ := (p.at_w₀ → q.at_w₀) ∧ (p.at_w₁ → q.at_w₁)
  at_w₁ := p.at_w₁ → q.at_w₁
  mono := fun ⟨_, h⟩ => h

/-- Kripke conjunction: pointwise, with monotonicity inherited. -/
def KProp.conj (p q : KProp) : KProp where
  at_w₀ := p.at_w₀ ∧ q.at_w₀
  at_w₁ := p.at_w₁ ∧ q.at_w₁
  mono := fun ⟨hp, hq⟩ => ⟨p.mono hp, q.mono hq⟩

-- ============================================================================
-- Section 3: The undetermined proposition
-- ============================================================================

/-- The canonical undetermined proposition: false at w₀, true at w₁.

This represents a proposition whose truth status has not yet been determined
at the base world but becomes determined at the extended world. It is the
simplest monotone predicate that is not constant. Monotonicity holds vacuously
by False.elim. -/
def P_undet : KProp where
  at_w₀ := False
  at_w₁ := True
  mono := False.elim

-- ============================================================================
-- Section 4: EM fails
-- ============================================================================

/-- Excluded middle fails at w₀ for the undetermined proposition.

Kripke EM would require (P ∨_K ¬_K P) to hold at all worlds. We show it
fails at w₀ for P_undet.

The disjunction (P ∨_K ¬_K P) at w₀ unfolds to:
  P_undet.at_w₀ ∨ (¬P_undet.at_w₀ ∧ ¬P_undet.at_w₁)
  = False ∨ (¬False ∧ ¬True)
  = False ∨ (True ∧ False)
  = False ∨ False
  = False

The first disjunct (P at w₀) is False directly.
The second disjunct (¬_K P at w₀) requires ¬P(w₁) = ¬True, which is False.

This is the fundamental phenomenon: P_undet is not yet true (so we can't
affirm it) but also not refutable (it WILL become true), so we can't deny it. -/
theorem em_fails_at_w₀ : ¬(KProp.disj P_undet P_undet.neg).at_w₀ := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hneg => exact hneg.2 trivial

/-- EM holds at w₁ — at the terminal world, everything is determined.

At w₁, P_undet.at_w₁ = True, so the first disjunct holds. This shows EM
doesn't fail everywhere — it fails precisely at worlds with accessible
futures that could change the truth value. -/
theorem em_holds_at_w₁ : (KProp.disj P_undet P_undet.neg).at_w₁ :=
  Or.inl trivial

-- ============================================================================
-- Section 5: Diaconescu's predicates in Kripke
-- ============================================================================

/-- Diaconescu's first predicate: pred_U(b) = (b = true ∨ P).

In the Kripke model, this becomes a KProp for each fixed b : Bool:
- pred_U(b) at w₀ = (b = true ∨ False) = (b = true)
- pred_U(b) at w₁ = (b = true ∨ True) = True -/
def kpred_U (b : Bool) : KProp where
  at_w₀ := b = true ∨ P_undet.at_w₀
  at_w₁ := b = true ∨ P_undet.at_w₁
  mono := fun h => h.elim (fun hb => Or.inl hb) (fun hp => Or.inr (P_undet.mono hp))

/-- Diaconescu's second predicate: pred_V(b) = (b = false ∨ P).

In the Kripke model:
- pred_V(b) at w₀ = (b = false ∨ False) = (b = false)
- pred_V(b) at w₁ = (b = false ∨ True) = True -/
def kpred_V (b : Bool) : KProp where
  at_w₀ := b = false ∨ P_undet.at_w₀
  at_w₁ := b = false ∨ P_undet.at_w₁
  mono := fun h => h.elim (fun hb => Or.inl hb) (fun hp => Or.inr (P_undet.mono hp))

-- ============================================================================
-- Section 6: Local agreement at w₁ (where P holds)
-- ============================================================================

/-- At w₁ (where P holds), pred_U and pred_V agree for all b.

Both pred_U(b).at_w₁ = (b = true ∨ True) = True and
pred_V(b).at_w₁ = (b = false ∨ True) = True. So they are biconditional.

This is the step of Diaconescu that WORKS locally: when P is true,
both predicates collapse to the trivially true proposition. -/
theorem agree_at_w₁ (b : Bool) :
    (kpred_U b).at_w₁ ↔ (kpred_V b).at_w₁ :=
  ⟨fun _ => Or.inr trivial, fun _ => Or.inr trivial⟩

-- ============================================================================
-- Section 7: Global disagreement
-- ============================================================================

/-- At w₀, pred_U(true) holds but pred_V(true) does not.

pred_U(true) at w₀ = (true = true ∨ False) = True  (by Or.inl rfl)
pred_V(true) at w₀ = (true = false ∨ False) = False (true ≠ false, and P(w₀) = False)

This is the concrete witness that pred_U ≠ pred_V globally. -/
theorem disagree_at_w₀ : (kpred_U true).at_w₀ ∧ ¬(kpred_V true).at_w₀ := by
  constructor
  · exact Or.inl rfl
  · intro h
    cases h with
    | inl hf => exact Bool.noConfusion hf
    | inr hp => exact hp

/-- The symmetric witness: pred_V(false) holds but pred_U(false) does not at w₀.

pred_V(false) at w₀ = (false = false ∨ False) = True
pred_U(false) at w₀ = (false = true ∨ False) = False -/
theorem disagree_at_w₀_sym : (kpred_V false).at_w₀ ∧ ¬(kpred_U false).at_w₀ := by
  constructor
  · exact Or.inl rfl
  · intro h
    cases h with
    | inl hf => exact Bool.noConfusion hf
    | inr hp => exact hp

-- ============================================================================
-- Section 8: The exact failure point of Diaconescu
-- ============================================================================

/-- The local step of Diaconescu works: P(w₁) → pred_U and pred_V agree at w₁.

When P holds at a world, both predicates become trivially true at that world.
This is the constructively valid direction. -/
theorem diaconescu_local_step :
    P_undet.at_w₁ → ∀ b, (kpred_U b).at_w₁ ↔ (kpred_V b).at_w₁ :=
  fun _ b => agree_at_w₁ b

/-- The global step of Diaconescu fails: pred_U and pred_V cannot agree at w₀.

Even though P(w₁) = True makes them agree at w₁, at w₀ (where P = False)
they diverge: pred_U(true) is true but pred_V(true) is false.

Diaconescu's proof needs: P → (pred_U = pred_V as global functions).
This requires propext to turn the local biconditional into global equality.
But in Kripke semantics, propext is not globally valid — two propositions
can be biconditional at one world and not at another. -/
theorem diaconescu_global_step_fails :
    ¬(∀ b, (kpred_U b).at_w₀ ↔ (kpred_V b).at_w₀) := by
  intro h
  have hv := (h true).mp (Or.inl rfl)
  cases hv with
  | inl hf => exact Bool.noConfusion hf
  | inr hp => exact hp

-- ============================================================================
-- Section 9: The gap between local and global IS the axiom boundary
-- ============================================================================

/-!
## The axiom boundary

The results above show a precise decomposition of Diaconescu's proof:

1. **Local agreement** (`agree_at_w₁`): When P holds at a world, pred_U and
   pred_V agree at that world. This is constructively valid — it uses nothing
   beyond the definitions.

2. **Global propagation** (the step that breaks): From local agreement at w₁,
   Diaconescu needs to conclude pred_U = pred_V as global objects. This
   requires propext (to turn biconditionals into equalities) operating at
   the GLOBAL level — treating propositions as having a single truth value
   rather than world-relative truth.

3. **Global disagreement** (`diaconescu_global_step_fails`): The predicates
   are NOT globally equal. At w₀ they diverge concretely.

The gap between steps 1 and 2 is exactly where propext would be needed,
and it is exactly where the constructive model refuses to go. Propext says
"equivalent propositions are equal" — but in Kripke semantics, equivalence
is local (world-by-world) while equality is global (across all worlds).

This is why the axiom profile of Diaconescu.lean is {propext}: propext is
the bridge that collapses local into global, and it is the ONLY bridge
needed (together with choice, which is taken as a hypothesis there).

The Kripke model shows that this bridge is not constructively valid: you
can have local equivalence without global equality. The model exists
constructively (axiom profile ∅), proving that no constructive derivation
of EM is possible — if one existed, it would hold in this model, but EM
demonstrably fails here (`em_fails_at_w₀`).
-/

/-- EM is not derivable from constructive principles alone.

If excluded middle were constructively derivable, it would hold in every
constructive model. The two-world Kripke frame IS a constructive model
(built with no axioms). But EM fails in it (`em_fails_at_w₀`). Therefore
EM is not constructively derivable.

We state this as: there exists a KProp for which EM fails at w₀. -/
theorem em_not_derivable : ∃ p : KProp, ¬(KProp.disj p p.neg).at_w₀ :=
  ⟨P_undet, em_fails_at_w₀⟩

end KripkeCountermodel

-- ============================================================================
-- Axiom verification: every declaration should show "does not depend on any axioms"
-- ============================================================================

#print axioms KripkeCountermodel.em_fails_at_w₀
#print axioms KripkeCountermodel.em_holds_at_w₁
#print axioms KripkeCountermodel.agree_at_w₁
#print axioms KripkeCountermodel.disagree_at_w₀
#print axioms KripkeCountermodel.disagree_at_w₀_sym
#print axioms KripkeCountermodel.diaconescu_local_step
#print axioms KripkeCountermodel.diaconescu_global_step_fails
#print axioms KripkeCountermodel.em_not_derivable
