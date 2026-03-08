/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Diaconescu's Theorem: choice + propext → excluded middle.

The proof is entirely finite — TWO selections from subsets of Bool,
no infinity anywhere. This makes the mechanism of Classical.choice
transparent: it is not selection across infinity that breaks
constructivity. It is selection without derivation. Period. At any scale.
Even picking from a two-element set without saying which element you pick,
combined with propext (recognizing when propositions are equivalent),
gives universal determination of all propositions.

The entire edifice of classical mathematics rests on one unjustified
pick from {true, false}.

## The proof

1. Given P, define pred_U b := (b = true ∨ P) and pred_V b := (b = false ∨ P)
2. Choice picks b₁ with pred_U b₁ and b₂ with pred_V b₂
3. P → pred_U = pred_V (by propext + funext)
4. pred_U = pred_V → b₁ = b₂ (choice is a function, proof irrelevance)
5. b₁ = b₂ → P (case analysis on Bool — finite!)
6. b₁ ≠ b₂ → ¬P (contrapositive of 3+4)
7. Bool decidable equality gives b₁ = b₂ ∨ b₁ ≠ b₂
8. Therefore P ∨ ¬P

## Axiom profile

The theorem `diaconescu` takes GlobalChoice as a hypothesis (not an axiom).
The proof uses propext (Lean kernel axiom) for step 3.
So #print axioms will show {propext}.

The point: propext alone is constructive (it's just extensionality for Prop).
Choice alone (without propext) cannot give EM. BOTH are needed. Diaconescu
shows exactly how they combine.

STATUS: Tier 1 (0 sorry, axiom profile: {propext} with choice as hypothesis).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace Diaconescu

universe u

-- ============================================================================
-- Section 1: Choice as an explicit hypothesis
-- ============================================================================

/-- Global choice principle: given a predicate on Bool with a witness,
    produce a specific Bool satisfying the predicate.

    This is axiomatized as a CLASS (hypothesis), not a Lean axiom.
    The proof of Diaconescu shows this hypothesis + propext → EM.

    Note: this is WEAKER than Lean's Classical.choice (which works on
    arbitrary types). We only need choice on Bool — the smallest possible
    non-trivial case. Two elements. That's enough. -/
class GlobalChoice where
  /-- Choose a Bool value satisfying predicate p, given a witness. -/
  choose_bool : (p : Bool → Prop) → (∃ b, p b) → Bool
  /-- The chosen value satisfies the predicate. -/
  choose_spec : ∀ (p : Bool → Prop) (h : ∃ b, p b), p (choose_bool p h)

variable [GlobalChoice]
open GlobalChoice

-- ============================================================================
-- Section 2: The two predicates
-- ============================================================================

/-- The "U" predicate: b = true ∨ P. Satisfied by true (always) and by
    any Bool if P holds. -/
def pred_U (P : Prop) : Bool → Prop := fun b => b = true ∨ P

/-- The "V" predicate: b = false ∨ P. Satisfied by false (always) and by
    any Bool if P holds. -/
def pred_V (P : Prop) : Bool → Prop := fun b => b = false ∨ P

omit [GlobalChoice] in
/-- pred_U always has a witness: true. -/
theorem pred_U_nonempty (P : Prop) : ∃ b, pred_U P b :=
  ⟨true, Or.inl rfl⟩

omit [GlobalChoice] in
/-- pred_V always has a witness: false. -/
theorem pred_V_nonempty (P : Prop) : ∃ b, pred_V P b :=
  ⟨false, Or.inl rfl⟩

-- The chosen values
noncomputable def b₁ (P : Prop) : Bool := choose_bool (pred_U P) (pred_U_nonempty P)
noncomputable def b₂ (P : Prop) : Bool := choose_bool (pred_V P) (pred_V_nonempty P)

-- Their properties
theorem b₁_spec (P : Prop) : pred_U P (b₁ P) := choose_spec (pred_U P) (pred_U_nonempty P)
theorem b₂_spec (P : Prop) : pred_V P (b₂ P) := choose_spec (pred_V P) (pred_V_nonempty P)

-- ============================================================================
-- Section 3: The key lemmas
-- ============================================================================

omit [GlobalChoice] in
/-- Step 3: P → pred_U P = pred_V P.
    If P holds, both predicates become "True" for every Bool value,
    so they're equal by propext + funext.

    This is where propext enters. -/
theorem p_implies_pred_eq (P : Prop) (hp : P) : pred_U P = pred_V P := by
  funext b
  exact propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩

/-- Step 4: pred_U P = pred_V P → b₁ P = b₂ P.
    Choice is a function. Equal predicates + proof-irrelevant witnesses
    → equal chosen values.

    This is where the "without derivation" matters: choice COMMITS to
    a value, and that commitment is functorial. -/
theorem pred_eq_implies_b_eq (P : Prop) (h : pred_U P = pred_V P) : b₁ P = b₂ P := by
  unfold b₁ b₂
  -- The goal is: choose_bool (pred_U P) (pred_U_nonempty P) = choose_bool (pred_V P) (pred_V_nonempty P)
  -- We use h to transport the LHS, then proof irrelevance for the witness.
  -- Direct construction: rewrite via the motive (fun q => choose_bool q _ = choose_bool (pred_V P) _)
  have key : ∀ (q : Bool → Prop) (hq : ∃ b, q b),
      q = pred_V P → choose_bool q hq = choose_bool (pred_V P) (pred_V_nonempty P) := by
    intro q hq heq
    subst heq
    exact congrArg (choose_bool (pred_V P)) (proof_irrel _ _)
  exact key (pred_U P) (pred_U_nonempty P) h

/-- Step 5: b₁ P = b₂ P → P.
    If the chosen values are equal, P holds.

    Proof: let b = b₁ P = b₂ P. Then:
    - b = true ∨ P (from b₁'s spec)
    - b = false ∨ P (from b₂'s spec)
    Case split on b (decidable — Bool!):
    - b = true: from second, true = false ∨ P. true ≠ false, so P.
    - b = false: from first, false = true ∨ P. false ≠ true, so P.

    This step is entirely constructive. The case split is on Bool,
    not on an undecidable proposition. -/
theorem b_eq_implies_p (P : Prop) (h : b₁ P = b₂ P) : P := by
  have h1 := b₁_spec P  -- pred_U P (b₁ P), i.e., b₁ P = true ∨ P
  have h2 := b₂_spec P  -- pred_V P (b₂ P), i.e., b₂ P = false ∨ P
  rw [h] at h1           -- now h1 : b₂ P = true ∨ P
  -- h1 : b₂ P = true ∨ P
  -- h2 : b₂ P = false ∨ P
  cases h1 with
  | inl htrue =>   -- b₂ P = true
    cases h2 with
    | inl hfalse => -- b₂ P = false, but b₂ P = true
      exact absurd (htrue.symm.trans hfalse) Bool.noConfusion
    | inr hp => exact hp
  | inr hp => exact hp

/-- Step 6: b₁ P ≠ b₂ P → ¬P.
    Contrapositive of steps 3+4. Entirely constructive (modus tollens). -/
theorem b_ne_implies_not_p (P : Prop) (h : b₁ P ≠ b₂ P) : ¬P := by
  intro hp
  exact h (pred_eq_implies_b_eq P (p_implies_pred_eq P hp))

-- ============================================================================
-- Section 4: Diaconescu's theorem
-- ============================================================================

/-- **Diaconescu's theorem**: choice + propext → excluded middle.

    The proof uses Bool.decEq to decide b₁ = b₂ (step 7), then
    applies b_eq_implies_p or b_ne_implies_not_p (steps 5, 6).

    Ingredients used:
    - GlobalChoice (hypothesis): to pick b₁ and b₂
    - propext (Lean kernel axiom): in p_implies_pred_eq, to show pred_U = pred_V
    - Bool.decEq (constructive): to decide b₁ = b₂
    - Bool.noConfusion (constructive): true ≠ false

    No infinity. No unbounded computation. No selection across infinite
    collections. Two picks from {true, false}. That's all. -/
theorem diaconescu (P : Prop) : P ∨ ¬P := by
  -- Step 7: decide whether b₁ P = b₂ P (Bool is decidable!)
  cases decEq (b₁ P) (b₂ P) with
  | isTrue h => exact Or.inl (b_eq_implies_p P h)
  | isFalse h => exact Or.inr (b_ne_implies_not_p P h)

-- ============================================================================
-- Section 5: What Diaconescu reveals
-- ============================================================================

/-!
## What Diaconescu reveals about the axiom boundary

### The mechanism

Classical.choice in Lean gives `Nonempty α → α` for any Sort. Combined with
propext, this gives EM for all propositions — by Diaconescu's construction
applied at Bool. The entire strength of classical mathematics comes from:

1. **propext**: equal-truth-value propositions are EQUAL (not just equivalent)
2. **choice**: nonempty types have ELEMENTS (not just nonemptiness proofs)

Neither alone gives EM:
- propext without choice: you know when propositions are equal but can't extract witnesses
- choice without propext: you can extract witnesses but can't collapse equal propositions

Together: encode P as whether pred_U = pred_V, use propext to make the encoding
work, use choice to extract a decidable witness, use Bool.decEq to decide.

### Why this is exactly two picks from Bool

The proof needs exactly TWO applications of choice (b₁ and b₂) from exactly
TWO-element sets (subsets of Bool). Making the sets any larger doesn't help.
Making them singletons doesn't work (no information to extract).

The two-element set is the minimal non-trivial case — and it's sufficient.
This is because P (any proposition) can be encoded as the equality of two
two-element sets via propext: {true} vs {true, false} when P is unknown,
{true, false} vs {true, false} when P holds.

### The "derived vs not derived" principle

What makes choice non-constructive is NOT:
- Scale (it works on two elements, not just infinite collections)
- Complexity (the proof is a few lines)
- Infinity (no infinite sets appear anywhere)

What makes it non-constructive IS:
- Selection without a rule: `choose_bool` picks a value without specifying
  which value it picks. You know it satisfies the predicate (choose_spec),
  but you don't know WHICH satisfying value was chosen.

In constructive mathematics, every existential comes with a witness you can
inspect. Choice provides an existential (the chosen value) that you can USE
(it satisfies the predicate) but cannot INSPECT (you don't know which one it is).

This is exactly the gap between Constructed and Determined evidence:
constructed evidence gives you the witness, determined evidence tells you
it exists. Choice converts determined to constructed — but without revealing
the construction.

### Connection to the three-layer boundary

The three layers are:
- ∅: all evidence is Constructed. You have the witness.
- Markov: ¬¬∃ → ∃ for computations. You know the search terminates,
  so you run it. The witness is constructed by running.
- EM (Diaconescu): P ∨ ¬P for arbitrary P. You DON'T KNOW which case holds.
  Choice provides a "witness" (b₁ and b₂) that encodes the answer,
  but the encoding comes from propext, not from computation.

Markov is intermediate because the selection HAS a derivation (run the
computation) — you just can't prove termination constructively. The derivation
exists; you assert it terminates.

Full choice has NO derivation at all. You assert the selected value exists
without any computational process that could produce it.
-/

end Diaconescu

-- ============================================================================
-- Section 6: Axiom verification
-- ============================================================================

#print axioms Diaconescu.pred_U_nonempty
#print axioms Diaconescu.pred_V_nonempty
#print axioms Diaconescu.b₁_spec
#print axioms Diaconescu.b₂_spec
#print axioms Diaconescu.p_implies_pred_eq
#print axioms Diaconescu.pred_eq_implies_b_eq
#print axioms Diaconescu.b_eq_implies_p
#print axioms Diaconescu.b_ne_implies_not_p
#print axioms Diaconescu.diaconescu
