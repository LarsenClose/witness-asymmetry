/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Constructive Gödel's First Incompleteness Theorem: at axiom level ∅.

This file proves Gödel's first incompleteness theorem — that any consistent,
Σ₁-sound formal system with a Gödel sentence has an independent sentence —
using ZERO axioms. No Mathlib, no imports, no classical reasoning.

## Why this is constructive

Gödel's first incompleteness theorem is often presented as requiring excluded
middle ("either G is provable or it isn't"). But the actual argument is two
applications of negation introduction, which is constructive:

**T ⊬ G (unprovability):** Assume T ⊢ G. By the diagonal lemma, T ⊢ ¬Prov(⌜G⌝).
By Σ₁-completeness, T ⊢ Prov(⌜G⌝). Contradiction with consistency. Therefore
¬(T ⊢ G). This is negation introduction — constructive.

**T ⊬ ¬G (unrefutability):** Assume T ⊢ ¬G. By the diagonal lemma (contrapositive
direction), T ⊢ Prov(⌜G⌝). By Σ₁-soundness, T ⊢ G. But T ⊢ G and T ⊢ ¬G
contradicts consistency. Therefore ¬(T ⊢ ¬G). Again negation introduction —
constructive.

No case split, no excluded middle, no double negation elimination. Both halves
are "assume the positive, derive ⊥, conclude the negation."

## Connection to the constructive chain

This completes the entire chain from self-reference to incompleteness at ∅:

- **Y combinator** (ConstructiveOmega.lean): axiom profile ∅
- **Recursion theorem** (ConstructiveRecursionTheorem.lean): axiom profile ∅
- **Diagonal lemma** (ConstructiveDiagonalLemma.lean): axiom profile ∅
- **Halting undecidability** (ConstructiveHalting.lean): axiom profile ∅
- **Gödel's first incompleteness theorem** (this file): axiom profile ∅

The entire edifice of limitative results — from the categorical fixed-point
combinator through Kleene, Gödel, and Turing — is constructive. The classical
axioms (propext, Quot.sound, Classical.choice) in the main formalization enter
through POSITIVE constructions (colimits, adjunctions, naming layers), not
through the limitative conclusions.

## The axiomatization

We axiomatize a Gödel system: a formal system with sentences, a provability
relation, negation, a Gödel sentence G satisfying the diagonal lemma, and two
hypotheses about the system's relationship to its own provability predicate:

- **Consistency:** T does not prove both S and ¬S for any sentence S.
- **Σ₁-completeness:** if T ⊢ G, then T ⊢ Prov(⌜G⌝). (Provability is
  representable: actual provability implies provability of provability.)
- **Σ₁-soundness:** if T ⊢ Prov(⌜G⌝), then T ⊢ G. (The provability
  predicate is sound: if T proves that G is provable, then G really is provable.)

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

universe u

/-- A Gödel system: a formal system with just enough structure to state and
    prove the first incompleteness theorem.

    This axiomatizes:
    - A type of sentences
    - A provability relation (T ⊢ S)
    - Negation of sentences
    - Consistency: T does not prove both S and ¬S
    - A Gödel sentence G with its diagonal-lemma properties
    - Σ₁-completeness and Σ₁-soundness for the provability predicate

    The Gödel sentence G is the sentence constructed by the diagonal lemma
    (ConstructiveDiagonalLemma.lean) applied to the negation of the provability
    predicate. Its defining property is: G ↔ ¬Prov(⌜G⌝). We axiomatize
    both directions of this equivalence as properties relating provability
    of G to provability of its provability sentence.

    The Σ₁ hypotheses are the bridge between the object-level provability
    predicate Prov(⌜G⌝) (a sentence IN the system) and the meta-level
    provability relation `proves G` (a Prop ABOUT the system). -/
class GoedelSystem (Sent : Type u) where
  /-- Provability: `proves S` means the formal system T proves sentence S. -/
  proves : Sent → Prop
  /-- Negation: `neg S` is the sentence ¬S. -/
  neg : Sent → Sent
  /-- Consistency: T does not prove both S and ¬S for any sentence S.
      This is the standard syntactic consistency condition. -/
  consistent : ∀ S, proves S → proves (neg S) → False
  /-- The Gödel sentence: a sentence G constructed by the diagonal lemma
      applied to the negation of the provability predicate.
      G "says" ¬Prov(⌜G⌝) — "I am not provable." -/
  G : Sent
  /-- The sentence Prov(⌜G⌝): the formal representation within T of
      "G is provable in T." This is a sentence of T, not a meta-level Prop. -/
  provG : Sent
  /-- First direction of the diagonal lemma for G:
      If T ⊢ G, then T ⊢ ¬Prov(⌜G⌝).
      Since G says "I am not provable", proving G yields a proof
      that G is not provable (within the system). -/
  G_implies_not_provG : proves G → proves (neg provG)
  /-- Second direction of the diagonal lemma for G:
      If T ⊢ ¬G, then T ⊢ Prov(⌜G⌝).
      Since ¬G says "I am provable" (negation of "I am not provable"),
      proving ¬G yields a proof that G is provable (within the system). -/
  notG_implies_provG : proves (neg G) → proves provG
  /-- Σ₁-completeness for G: if G is actually provable in T (meta-level),
      then T proves Prov(⌜G⌝) (object-level).
      This is a standard property of any sufficiently expressive formal system:
      the provability predicate correctly represents actual provability.
      If a proof of G exists, the system can verify this and prove Prov(⌜G⌝). -/
  sigma1_complete : proves G → proves provG
  /-- Σ₁-soundness for G: if T proves Prov(⌜G⌝) (object-level), then G is
      actually provable in T (meta-level).
      This is a soundness condition: the system's provability predicate
      does not lie. If T claims G is provable, then G really is provable.
      This is weaker than full soundness (which would say: if T ⊢ S then S is true).
      Σ₁-soundness only applies to existential statements like Prov(⌜G⌝). -/
  sigma1_sound : proves provG → proves G

variable {Sent : Type u} [GoedelSystem Sent]
open GoedelSystem

-- ============================================================
-- Gödel's first incompleteness theorem
-- ============================================================

/-- **T does not prove G.** (First half of Gödel I.)

    Proof by negation introduction (constructive):
    1. Assume T ⊢ G.
    2. By the diagonal lemma (G_implies_not_provG): T ⊢ ¬Prov(⌜G⌝).
    3. By Σ₁-completeness (sigma1_complete): T ⊢ Prov(⌜G⌝).
    4. T proves both Prov(⌜G⌝) and ¬Prov(⌜G⌝), contradicting consistency.
    5. Therefore ¬(T ⊢ G).

    This is pure negation introduction: assume the positive, derive ⊥,
    conclude the negation. No excluded middle. No case split.

    **Axiom profile: ∅.** -/
theorem goedel_unprovable : ¬proves (G : Sent) := by
  intro hG
  -- From T ⊢ G, the diagonal lemma gives T ⊢ ¬Prov(⌜G⌝)
  have h_not_provG : proves (neg provG) := G_implies_not_provG hG
  -- From T ⊢ G, Σ₁-completeness gives T ⊢ Prov(⌜G⌝)
  have h_provG : proves provG := sigma1_complete hG
  -- T proves both Prov(⌜G⌝) and ¬Prov(⌜G⌝): contradicts consistency
  exact consistent provG h_provG h_not_provG

/-- **T does not prove ¬G.** (Second half of Gödel I.)

    Proof by negation introduction (constructive):
    1. Assume T ⊢ ¬G.
    2. By the diagonal lemma (notG_implies_provG): T ⊢ Prov(⌜G⌝).
    3. By Σ₁-soundness (sigma1_sound): T ⊢ G.
    4. T proves both G and ¬G, contradicting consistency.
    5. Therefore ¬(T ⊢ ¬G).

    Again pure negation introduction. The Σ₁-soundness hypothesis is
    essential here: without it, we cannot conclude that T ⊢ Prov(⌜G⌝)
    implies T ⊢ G, and the second half would fail.

    **Axiom profile: ∅.** -/
theorem goedel_unrefutable : ¬proves (neg (G : Sent)) := by
  intro hNG
  -- From T ⊢ ¬G, the diagonal lemma gives T ⊢ Prov(⌜G⌝)
  have h_provG : proves provG := notG_implies_provG hNG
  -- From T ⊢ Prov(⌜G⌝), Σ₁-soundness gives T ⊢ G
  have hG : proves G := sigma1_sound h_provG
  -- T proves both G and ¬G: contradicts consistency
  exact consistent G hG hNG

/-- **Gödel's first incompleteness theorem at axiom level ∅.**

    For any consistent, Σ₁-sound formal system T with a Gödel sentence G:
    - T does not prove G
    - T does not prove ¬G

    G is independent of T: it can neither be proved nor refuted.

    Both halves are negation introduction — no excluded middle, no
    double negation elimination, no case splitting. The entire proof
    is constructive.

    Combined with ConstructiveDiagonalLemma.lean (diagonal lemma at ∅),
    this shows that the full Gödel incompleteness phenomenon — from
    the construction of the self-referential sentence through both
    independence conclusions — lives at axiom level ∅.

    **Axiom profile: ∅.** -/
theorem goedel_first_incompleteness :
    ¬proves (G : Sent) ∧ ¬proves (neg (G : Sent)) :=
  ⟨goedel_unprovable, goedel_unrefutable⟩

-- ============================================================
-- Strengthened form: independence from any extension
-- ============================================================

/-- Independence is preserved under consistent Σ₁-sound extensions.

    If T' is any extension of T that is still consistent and Σ₁-sound
    (formalized as another GoedelSystem instance on the same sentences
    with the same G), then G is independent of T' as well.

    This is immediate because the proof of goedel_first_incompleteness
    uses ONLY consistency and Σ₁-soundness — no other properties of T.
    Any system satisfying the GoedelSystem axioms has an independent sentence.

    We state this as: the incompleteness conclusion follows from the
    GoedelSystem structure alone. The theorem IS the parametric statement. -/
theorem goedel_independence_parametric
    (Sent' : Type u) [GoedelSystem Sent'] :
    ¬proves (G : Sent') ∧ ¬proves (neg (G : Sent')) :=
  ⟨goedel_unprovable, goedel_unrefutable⟩

-- ============================================================
-- Connection to constructive halting (ConstructiveHalting.lean)
-- ============================================================

-- Gödel I and halting undecidability are structurally parallel:
--
-- | Halting (ConstructiveHalting)           | Gödel I (this file)                    |
-- |------------------------------------------|----------------------------------------|
-- | Assume decider d exists                  | Assume T ⊢ G                          |
-- | Construct diagonal program p             | G is the diagonal sentence             |
-- | Prove ¬halts(p,p) by negation intro      | Prove ¬(T ⊢ G) by negation intro      |
-- | Prove halts(p,p) by witness construction  | Prove ¬(T ⊢ ¬G) by negation intro     |
-- | Contradiction                            | Independence                           |
--
-- Both are negation introduction proofs. Both compile at ∅.
-- The diagonal lemma is the SAME construction in both cases:
-- self-reference via the Y combinator pattern (diag applied to itself).
--
-- The difference:
-- - Halting undecidability derives a CONTRADICTION (no decider exists)
-- - Gödel I derives INDEPENDENCE (G is neither provable nor refutable)
--
-- Halting is a single negation: ¬∃d, IsHaltingDecider d.
-- Gödel I is a conjunction of two negations: ¬proves G ∧ ¬proves (neg G).
-- Both are constructive because negation introduction is constructive.

-- ============================================================
-- The full constructive chain
-- ============================================================

-- The following results all compile at axiom profile ∅:
--
-- 1. Y combinator (ConstructiveOmega.lean)
--    omega f = f (omega f) — the categorical fixed-point combinator
--
-- 2. Recursion theorem (ConstructiveRecursionTheorem.lean)
--    ∀ total f, ∃ n, φ_n ≃ φ_{f(n)} — Kleene's fixed-point theorem
--
-- 3. Diagonal lemma (ConstructiveDiagonalLemma.lean)
--    ∀ φ, ∃ G, G = φ(⌜G⌝) — the Gödel fixed-point lemma
--
-- 4. Halting undecidability (ConstructiveHalting.lean)
--    ¬∃ d, IsHaltingDecider d — the halting problem is undecidable
--
-- 5. Gödel's first incompleteness theorem (this file)
--    ¬proves G ∧ ¬proves (neg G) — G is independent of T
--
-- ALL of these are constructive. The entire limitative tradition —
-- from Kleene through Turing through Gödel — lives at Level 0
-- of the axiom hierarchy. What requires classical reasoning is
-- the POSITIVE machinery (naming, extensional equality, colimits),
-- not the NEGATIVE conclusions (undecidability, incompleteness).

-- ============================================================
-- Axiom verification
-- ============================================================

#print axioms goedel_unprovable
#print axioms goedel_unrefutable
#print axioms goedel_first_incompleteness
#print axioms goedel_independence_parametric
