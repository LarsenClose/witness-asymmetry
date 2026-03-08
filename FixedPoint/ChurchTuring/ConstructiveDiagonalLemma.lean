/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Constructive Diagonal Lemma: the Gödel fixed-point lemma at axiom level ∅.

This file proves the diagonal lemma — the construction of the Gödel sentence —
using ZERO axioms. Like ConstructiveRecursionTheorem.lean: no Mathlib,
no imports, no classical reasoning.

## The theorem

For any formula φ(x) with one free variable (given as a code c_φ), there
exists a sentence G such that:

  G = φ(⌜G⌝)

where ⌜G⌝ is the Gödel code of G. The sentence G is CONSTRUCTED:

  1. Let d = diag(c_φ), the code for x ↦ φ(sub(x, x))
  2. Set G = instantiate d d
  3. Then G = instantiate d d
           = instantiate c_φ (sub d d)         — by diag_spec
           = instantiate c_φ (goedel G)        — by sub_spec (backwards)

This is structurally identical to the recursion theorem:

  | Recursion theorem (ConstructiveRecursionTheorem) | Diagonal lemma (this file)            |
  |---------------------------------------------------|---------------------------------------|
  | smn (specialization / currying)                   | sub (substitution / Gödel coding)     |
  | diag_closure e_f                                  | diag c_φ                              |
  | smn(e, e) = fixedPointIndex                       | instantiate d d = goedel_sentence     |
  | φ_n ≃ φ_{f(n)}                                   | G = φ(⌜G⌝)                           |

Both are instances of the categorical Y combinator applied at different levels:
the recursion theorem at the level of partial functions (programs computing the
same function), the diagonal lemma at the level of sentences (syntactic identity
of formal expressions).

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

universe u

/-- A formal system with Gödel numbering: the minimal structure needed for
    the diagonal lemma.

    This axiomatizes:
    - A type of sentences (formal expressions)
    - A type of codes (Gödel numbers)
    - Gödel encoding: every sentence has a code
    - Instantiation: plugging a code into a formula to produce a sentence
    - Substitution: computing the code of an instantiation (without decoding)
    - Diagonalization: the system can express the self-referential
      composition x ↦ φ(sub(x, x))

    This is the sentence-level analogue of NamingSystem from
    ConstructiveRecursionTheorem.lean. Where NamingSystem axiomatizes
    program evaluation (φ_e(x) = v), DiagonalSystem axiomatizes
    sentence construction (instantiate c n = a sentence).

    The diagonal lemma here corresponds to recursion_theorem there. -/
class DiagonalSystem (Sent : Type u) where
  /-- Codes (Gödel numbers) for sentences. -/
  Code : Type u
  /-- Gödel numbering: every sentence has a code. -/
  goedel : Sent → Code
  /-- Instantiation: given a formula code c and an argument code n,
      produce the sentence obtained by substituting n for the free
      variable in the formula coded by c. -/
  instantiate : Code → Code → Sent
  /-- Substitution function on codes: computes the code of the result
      of instantiation without needing to decode.
      This is the naming-level analogue of smn: it "curries" at the
      level of codes. -/
  sub : Code → Code → Code
  /-- Substitution correctly computes the code of instantiation. -/
  sub_spec : ∀ c n, goedel (instantiate c n) = sub c n
  /-- Diagonalization: given a formula code c_φ, produce the code for
      the formula x ↦ φ(sub(x, x)).

      This is the sentence-level analogue of diag_closure from
      ConstructiveRecursionTheorem.lean. Where diag_closure produces
      a program computing g(x, y) = φ_{f(smn(x,x))}(y), diag produces
      a formula code for x ↦ φ(sub(x, x)).

      This is a CLOSURE PROPERTY of the formal system (the system can
      express this particular self-referential composition), not the
      diagonal lemma itself. -/
  diag : Code → Code
  /-- Diagonalization specification: instantiating diag(c_φ) at n
      gives the same sentence as instantiating c_φ at sub(n, n). -/
  diag_spec : ∀ c_phi n, instantiate (diag c_phi) n = instantiate c_phi (sub n n)

variable {Sent : Type u} [DiagonalSystem Sent]
open DiagonalSystem

/-- The Gödel sentence construction: given a formula code c_φ, construct
    the self-referential sentence G.

    G = instantiate(d, d) where d = diag(c_φ).

    This is the sentence-level analogue of:
      fixedPointIndex(e_f) = smn(e, e) where e = diag_closure(e_f)
    from ConstructiveRecursionTheorem.lean. The structural parallel:
    - diag(c_φ) plays the role of diag_closure(e_f)
    - instantiate(d, d) plays the role of smn(e, e) -/
def goedel_sentence (c_phi : DiagonalSystem.Code Sent) : Sent :=
  instantiate (diag c_phi) (diag c_phi)

/-- **The diagonal lemma at axiom level ∅.**

    For any formula code c_φ, the Gödel sentence G satisfies:

      G = instantiate c_φ (goedel G)

    That is, G says "I am the sentence obtained by applying φ to my
    own Gödel number." This is the diagonal lemma / fixed-point lemma
    for formal sentences.

    The proof is purely equational:
    1. G = instantiate d d                              — by definition
    2.   = instantiate c_φ (sub d d)                    — by diag_spec
    3.   = instantiate c_φ (goedel (instantiate d d))   — by sub_spec (backwards)
    4.   = instantiate c_φ (goedel G)                   — by definition

    Each step is a direct application of the axioms. No case analysis,
    no excluded middle, no choice principle.

    **Axiom profile: ∅.** -/
theorem diagonal_lemma (c_phi : DiagonalSystem.Code Sent) :
    goedel_sentence c_phi = instantiate c_phi (goedel (goedel_sentence c_phi)) :=
  -- Let d = diag c_phi. We show:
  --   instantiate d d = instantiate c_phi (goedel (instantiate d d))
  --
  -- Step 1: diag_spec: instantiate d d = instantiate c_phi (sub d d)
  -- Step 2: sub_spec:  goedel (instantiate d d) = sub d d
  -- Step 3: Combine:   sub d d = goedel (instantiate d d)  [symm of step 2]
  --         So instantiate c_phi (sub d d) = instantiate c_phi (goedel (instantiate d d))
  --         Chain with step 1 to close.
  let d := diag c_phi
  have h1 : instantiate d d = instantiate c_phi (sub d d) :=
    diag_spec c_phi d
  have h2 : sub d d = goedel (instantiate d d) :=
    (sub_spec d d).symm
  h1.trans (congrArg (instantiate c_phi) h2)

/-- The Gödel code of the Gödel sentence equals what substitution computes.

    This is the "code-level" form of the diagonal lemma:
    ⌜G⌝ = sub(d, d) where d = diag(c_φ). -/
theorem goedel_sentence_code (c_phi : DiagonalSystem.Code Sent) :
    goedel (goedel_sentence c_phi) = sub (diag c_phi) (diag c_phi) := by
  unfold goedel_sentence
  exact sub_spec (diag c_phi) (diag c_phi)

-- **Incompleteness reading**: if the formal system can express its own
-- provability predicate as a formula with code c_prov, and if provability
-- is sound (everything provable is true), then the Gödel sentence for
-- the negation of provability is true but unprovable.
--
-- We do not axiomatize negation or truth here — that would require
-- additional structure beyond what the diagonal lemma needs. Instead,
-- we simply note that the diagonal lemma CONSTRUCTS the sentence G
-- and PROVES the fixed-point equation. The incompleteness argument
-- is a CONSEQUENCE of this construction plus additional properties
-- of the formal system (soundness, consistency, expressiveness of
-- negation). The construction itself is axiom-free.

-- ============================================================
-- Connection to the recursion theorem
-- ============================================================

-- The diagonal lemma and the recursion theorem are the same theorem.
--
-- Both construct a fixed point by the same method:
-- - Take the diagonal operation (diag / diag_closure)
-- - Apply it to itself (instantiate d d / smn e e)
-- - The fixed-point equation follows from the specification
--   of the diagonal operation plus the specification of the
--   "coding" operation (sub / smn)
--
-- The difference is purely in what the fixed point IS:
-- - Recursion theorem: a program index n with φ_n ≃ φ_{f(n)}
-- - Diagonal lemma: a sentence G with G = φ(⌜G⌝)
--
-- Both compile at ∅ because both are CONSTRUCTIONS — they hand
-- you the witness (the sentence, the index) and prove the
-- equation by unfolding definitions. No existence claim is made
-- that would require choice; no case split is made that would
-- require excluded middle.

-- ============================================================
-- Axiom verification
-- ============================================================

#print axioms goedel_sentence
#print axioms diagonal_lemma
#print axioms goedel_sentence_code
