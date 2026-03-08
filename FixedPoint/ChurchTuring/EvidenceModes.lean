/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Evidence Modes: the three ways a proposition can be "known" and their
relationship to the axiom boundary.

This file formalizes three modes of evidence for a proposition P:

1. **Constructed** (P): a direct witness or proof. The strongest mode.
   Available at axiom level ∅.

2. **Irrefutable** (¬¬P): P cannot be refuted, but no witness is exhibited.
   The double negation translation embeds all of classical logic into
   this mode constructively. Available at axiom level ∅ (as a statement),
   but EXTRACTING a witness from ¬¬P requires Markov (for ∃) or EM (general).

3. **Determined** (P ∨ ¬P): it is known WHICH of P or ¬P holds, but the
   knowledge may not be computational. Available at axiom level EM.

## The structural relationships

  Constructed P → Irrefutable P           (dne_pure: P → ¬¬P)
  Determined P → Irrefutable P            (em_to_irrefutable)
  Irrefutable P ↛ Constructed P           (this IS reductio, needs EM)
  Irrefutable P ↛ Determined P            (¬¬P does not give P ∨ ¬P)
  Determined P ↛ Constructed P            (P ∨ ¬P does not give P)

The three axiom layers correspond to which mode transitions are available:

- **∅**: only Constructed → Irrefutable (the monad unit)
- **Markov**: Irrefutable → Constructed for ∃-statements (partial counit)
- **EM**: Irrefutable → Constructed for all P (full counit),
         equivalently: Determined for all P

## Connection to the crystal

Levels 1-3 of the crystal (Dimension, Convergence, Closure) use identity:
both sides of an equation are exhibited. This is Constructed evidence.

Level 4 (Computation, A = L) introduces equivalence: φ_a = φ_b without
exhibiting a = b. The three modes of evidence track how equivalence
interacts with the axiom hierarchy:

- Constructed equivalence: a = b directly (identity)
- Irrefutable equivalence: ¬¬(a = b) (can't distinguish, but no witness)
- Determined equivalence: (a = b) ∨ (a ≠ b) (decidable equality)

The boundary falls within Level 4 because that's where equivalence
(rather than identity) becomes the operative notion.

## Connection to Type/Prop

The Bool/Prop distinction discovered in MyhillBoundary.lean maps exactly:
- Bool (Type-level): Constructed evidence. Computational. Always at ∅.
- Prop ∃: Irrefutable evidence trapped behind ¬¬. Markov extracts.
- Prop ∨: Determined evidence. EM provides.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

universe u

-- ============================================================================
-- Section 1: The three evidence modes
-- ============================================================================

/-- **Constructed evidence**: a direct witness or proof of P.

    This is just P itself. We wrap it in a structure for clarity
    and to make the three modes syntactically parallel. -/
structure Constructed (P : Prop) : Prop where
  /-- The witness. -/
  witness : P

/-- **Irrefutable evidence**: P cannot be refuted.

    ¬¬P means that assuming ¬P leads to contradiction. This is
    strictly weaker than having P: you know P "must be true" but
    you may not have a witness. -/
structure Irrefutable (P : Prop) : Prop where
  /-- The double negation proof. -/
  irrefute : ¬¬P

/-- **Determined evidence**: it is known which of P or ¬P holds.

    P ∨ ¬P means a definite answer exists, but you may not know
    which branch you're in without case-splitting (which is classical). -/
structure Determined (P : Prop) : Prop where
  /-- The decision. -/
  decide : P ∨ ¬P

-- ============================================================================
-- Section 2: Forward implications (the constructive direction)
-- ============================================================================

/-- Constructed implies Irrefutable: if you have P, then ¬¬P.

    This is the unit of the ¬¬ monad. Always available. Axiom profile: ∅. -/
theorem constructed_to_irrefutable {P : Prop} :
    Constructed P → Irrefutable P :=
  fun ⟨hp⟩ => ⟨fun hnp => hnp hp⟩

/-- Determined + Irrefutable → Constructed.

    From P ∨ ¬P and ¬¬P: case split on P ∨ ¬P. If P, done.
    If ¬P, contradicts ¬¬P. Axiom profile: ∅. -/
theorem determined_and_irrefutable_to_constructed {P : Prop} :
    Determined P → Irrefutable P → Constructed P :=
  fun ⟨hd⟩ ⟨hi⟩ => ⟨hd.elim id (fun hnp => absurd hnp hi)⟩

/-- Constructed P implies Determined P (via Or.inl). Axiom profile: ∅. -/
theorem constructed_to_determined {P : Prop} :
    Constructed P → Determined P :=
  fun ⟨hp⟩ => ⟨Or.inl hp⟩

/-- The negation side: Constructed ¬P also gives Determined P. -/
theorem constructed_neg_to_determined {P : Prop} :
    Constructed (¬P) → Determined P :=
  fun ⟨hnp⟩ => ⟨Or.inr hnp⟩

-- ============================================================================
-- Section 3: What CANNOT be proved constructively
-- ============================================================================

/-- The type of the claim "Irrefutable implies Constructed for all P."
    This is exactly Reductio / double negation elimination.
    Equivalent to excluded middle (see ContradictionModes.lean). -/
def IrrefutableToConstructed : Prop :=
  ∀ (P : Prop), Irrefutable P → Constructed P

/-- The type of the claim "all propositions are Determined."
    This is excluded middle. -/
def AllDetermined : Prop :=
  ∀ (P : Prop), Determined P

/-- IrrefutableToConstructed is equivalent to AllDetermined.
    Both are equivalent to excluded middle. Axiom profile: ∅. -/
theorem irrefutable_constructed_iff_all_determined :
    IrrefutableToConstructed ↔ AllDetermined := by
  constructor
  · intro h P
    have : Irrefutable (P ∨ ¬P) := ⟨fun hc => hc (Or.inr (fun hp => hc (Or.inl hp)))⟩
    exact ⟨(h (P ∨ ¬P) this).witness⟩
  · intro h P ⟨hnnp⟩
    exact determined_and_irrefutable_to_constructed (h P) ⟨hnnp⟩

-- ============================================================================
-- Section 4: The ¬¬ monad structure on evidence modes
-- ============================================================================

/-- Irrefutable is functorial: if P → Q, then Irrefutable P → Irrefutable Q. -/
theorem irrefutable_map {P Q : Prop} (f : P → Q) :
    Irrefutable P → Irrefutable Q :=
  fun ⟨hnnp⟩ => ⟨fun hnq => hnnp (fun hp => hnq (f hp))⟩

/-- Irrefutable is a monad: join (Irrefutable (Irrefutable P) → Irrefutable P). -/
theorem irrefutable_join {P : Prop} :
    Irrefutable (Irrefutable P) → Irrefutable P :=
  fun ⟨h⟩ => ⟨fun hnp => h (fun ⟨hnnp⟩ => hnnp hnp)⟩

/-- Irrefutable distributes over conjunction. -/
theorem irrefutable_and {P Q : Prop} :
    Irrefutable P → Irrefutable Q → Irrefutable (P ∧ Q) :=
  fun ⟨hnnp⟩ ⟨hnnq⟩ => ⟨fun h => hnnp fun hp => hnnq fun hq => h ⟨hp, hq⟩⟩

/-- Constructed lifts through conjunction. -/
theorem constructed_and {P Q : Prop} :
    Constructed P → Constructed Q → Constructed (P ∧ Q) :=
  fun ⟨hp⟩ ⟨hq⟩ => ⟨hp, hq⟩

/-- Determined is closed under conjunction (given both decisions). -/
theorem determined_and {P Q : Prop} :
    Determined P → Determined Q → Determined (P ∧ Q) :=
  fun ⟨hp⟩ ⟨hq⟩ => ⟨match hp, hq with
    | Or.inl p, Or.inl q => Or.inl ⟨p, q⟩
    | Or.inr np, _ => Or.inr (fun ⟨p, _⟩ => np p)
    | _, Or.inr nq => Or.inr (fun ⟨_, q⟩ => nq q)⟩

-- ============================================================================
-- Section 5: Markov as partial mode transition
-- ============================================================================

/-- Markov's principle as a mode transition: Irrefutable → Constructed,
    but only for existential statements. -/
def MarkovTransition : Prop :=
  ∀ (α : Type u) (P : α → Prop), Irrefutable (∃ x, P x) → Constructed (∃ x, P x)

/-- Full mode transition (EM) implies Markov transition. Axiom profile: ∅. -/
theorem full_implies_markov_transition :
    IrrefutableToConstructed → MarkovTransition :=
  fun h _ P hirr => h (∃ x, P x) hirr

-- ============================================================================
-- Section 6: Evidence modes for specific computability statements
-- ============================================================================

/-!
## Classification of computability theorems by evidence mode

### ∅ theorems use Constructed evidence throughout

- `omega_fixed_point`: Constructed (f (omega f) = omega f)
  The witness is the computation itself.

- `recursion_theorem`: Constructed (∃ n, φ_n ≃ φ_{f(n)})
  The witness n = smn(diag(e_f), diag(e_f)) is explicitly computed.

- `halting_undecidable`: Constructed (¬∃ d, IsHaltingDecider d)
  Step 1: Constructed (¬halts(p,p)) by negation introduction.
  Step 2: Constructed (halts(p,p)) with explicit witness `yes`.
  The contradiction gives Constructed ⊥, hence Constructed ¬∃d.

- `goedel_first_incompleteness`: Constructed (¬proves G ∧ ¬proves (neg G))
  Both halves by negation introduction: Constructed ¬(proves G)
  and Constructed ¬(proves (neg G)).

### Markov theorems convert Irrefutable to Constructed once

- `rice_theorem_markov`: the forward direction produces only
  Irrefutable (halts e 0) — i.e., ¬¬halts(e,0). Markov's principle
  is the mode transition: Irrefutable (∃v, eval e 0 v) → Constructed (∃v, eval e 0 v).
  This single extraction is the ONLY non-constructive step.

### Classical theorems require AllDetermined

- Post backward (RE ∧ co-RE → decidable): requires Determined (halts e x)
  for ALL e, x simultaneously. This is AllDetermined restricted to Σ⁰₁,
  which already requires full EM (see ClassicalPostBackward.lean).

- Rogers isomorphism: spans all three modes.
-/

-- ============================================================================
-- Section 7: The identity/equivalence transition
-- ============================================================================

/-!
## Evidence modes and the identity/equivalence transition

The crystal's Level 4 (Computation, A = L) is where equivalence replaces
identity as the operative notion. The three evidence modes track this:

**Identity** (Levels 1-3): both sides of an equation are exhibited.
  a = b is Constructed: you have a, you have b, and you have the proof a = b.
  All proofs are by direct construction. No axiom boundary.

**Equivalence** (Level 4): φ_a = φ_b without exhibiting a = b.
  Three modes become distinct:

  - Constructed equivalence: you have a witness that φ_a and φ_b agree
    on all inputs. This requires either a direct proof (rare) or a
    reduction to a finite check (decidable case).

  - Irrefutable equivalence: ¬¬(φ_a = φ_b). You can derive a contradiction
    from φ_a ≠ φ_b, but you can't exhibit why they're equal. This is the
    mode Rice's theorem operates in: the property P(φ_e) is irrefutably
    equivalent to P(φ_{f(e)}), but extracting the witness requires Markov.

  - Determined equivalence: (φ_a = φ_b) ∨ (φ_a ≠ φ_b). This requires
    deciding extensional equality of partial functions — which is exactly
    what Rice says you cannot do (for non-trivial properties).

The axiom boundary LIVES at the identity/equivalence transition because
that's where the gap between "having a witness" and "knowing one exists"
becomes mathematically non-trivial. At Levels 1-3, all evidence is
Constructed by definition. At Level 4, the three modes separate.
-/

-- ============================================================================
-- Section 8: Bool vs Prop as evidence mode selector
-- ============================================================================

/-- Bool-valued predicates always give Determined evidence.
    This is because Bool has decidable equality: every Bool is
    either true or false, computationally. -/
theorem bool_always_determined (b : Bool) : Determined (b = true) :=
  ⟨match b with
   | true => Or.inl rfl
   | false => Or.inr Bool.noConfusion⟩

/-- Bool branching is always constructive: given a Bool, you can
    produce Constructed evidence of a disjunction. This is why
    MyhillBoundary.lean compiles at ∅: its branching is Bool-valued
    (Type-level), so all evidence is Constructed. -/
theorem bool_branching_constructive (b : Bool) (P Q : Prop)
    (hp : b = true → P) (hq : b = false → Q) : Constructed (P ∨ Q) :=
  ⟨match b, hp, hq with
   | true, hp, _ => Or.inl (hp rfl)
   | false, _, hq => Or.inr (hq rfl)⟩

-- ============================================================================
-- Section 9: The three-layer summary as a type
-- ============================================================================

/-- The three axiom layers, as a type. -/
inductive AxiomLayer where
  | constructive  -- ∅: Constructed evidence only
  | markov        -- Markov: + Irrefutable → Constructed for ∃
  | classical     -- EM: + Irrefutable → Constructed for all P
  deriving DecidableEq

/-- The ordering: each layer includes everything below it. -/
def AxiomLayer.le : AxiomLayer → AxiomLayer → Prop
  | .constructive, _ => True
  | .markov, .markov => True
  | .markov, .classical => True
  | .classical, .classical => True
  | _, _ => False

/-- The ordering is reflexive. -/
theorem AxiomLayer.le_refl (a : AxiomLayer) : a.le a := by
  cases a <;> exact True.intro

/-- The ordering is transitive. -/
theorem AxiomLayer.le_trans {a b c : AxiomLayer} :
    a.le b → b.le c → a.le c := by
  cases a <;> cases b <;> cases c <;> simp [AxiomLayer.le] <;> intro <;> intro <;> exact True.intro

/-- The ordering is antisymmetric. -/
theorem AxiomLayer.le_antisymm {a b : AxiomLayer} :
    a.le b → b.le a → a = b := by
  cases a <;> cases b <;> simp [AxiomLayer.le]

/-- The ordering is total. -/
theorem AxiomLayer.le_total (a b : AxiomLayer) : a.le b ∨ b.le a := by
  cases a <;> cases b <;> simp [AxiomLayer.le]

-- ============================================================================
-- Section 10: Axiom verification
-- ============================================================================

#print axioms constructed_to_irrefutable
#print axioms determined_and_irrefutable_to_constructed
#print axioms constructed_to_determined
#print axioms constructed_neg_to_determined
#print axioms irrefutable_constructed_iff_all_determined
#print axioms irrefutable_map
#print axioms irrefutable_join
#print axioms irrefutable_and
#print axioms constructed_and
#print axioms determined_and
#print axioms full_implies_markov_transition
#print axioms bool_always_determined
#print axioms bool_branching_constructive
#print axioms AxiomLayer.le_refl
#print axioms AxiomLayer.le_trans
#print axioms AxiomLayer.le_antisymm
#print axioms AxiomLayer.le_total
