/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Constructive Recursion Theorem: Kleene's recursion theorem at axiom level ∅.

This file proves the recursion theorem — the naming-level analogue of the
Y combinator — using ZERO axioms. Like ConstructiveOmega.lean: no Mathlib,
no imports, no classical reasoning.

## The theorem

For any total computable function f (given as a program index e_f), there
exists a program index n such that φ_n and φ_{f(n)} compute the same
partial function:

  ∀ y v, eval_rel n y v ↔ eval_rel (f n) y v

The proof CONSTRUCTS n = smn(e, e) where e is an index for the function
g(x, y) = φ_{f(smn(x,x))}(y). This is purely computational — no case
analysis, no excluded middle, no choice.

## Connection to ConstructiveOmega

This is the SAME fixed-point theorem as omega_fixed_point, instantiated
at the naming level rather than the categorical level:

  | Categorical (ConstructiveOmega) | Naming (this file)           |
  |----------------------------------|------------------------------|
  | cur (curry)                      | smn (specialization)         |
  | fwd/bwd (Lambek iso)            | name/evaluate                |
  | selfApp (A ⊗ L → L)            | self-application φ_x(x)     |
  | omega(f)                         | fixedPointIndex(e_f)         |
  | omega_fixed_point                | recursion_theorem            |

Both compile at ∅ because both are CONSTRUCTIONS — they hand you the
witness rather than proving existence by contradiction.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

universe u

/-- A naming system: the minimal structure of a numbering/Gödel coding.

    This axiomatizes:
    - A type of programs (indices into a universal computation)
    - Relational evaluation (partial: a program may not halt on all inputs)
    - Pairing and projection (total, computable)
    - S-m-n (specialization / partial application)
    - Diagonal closure (the language can express the self-referential
      composition needed for the recursion theorem)

    This is the naming-level analogue of ReflCat from ConstructiveOmega.lean.
    Where ReflCat axiomatizes the categorical structure (tensor, ihom, curry),
    NamingSystem axiomatizes the programming structure (eval, smn, pair).
    The recursion theorem here corresponds to omega_fixed_point there. -/
class NamingSystem (Prog : Type u) where
  /-- Relational evaluation: eval_rel e x v means "program e on input x
      produces value v." Using a relation rather than a partial function
      avoids any need for classical logic to handle partiality. -/
  eval_rel : Prog → Prog → Prog → Prop
  /-- Evaluation is deterministic: if e on x produces both v and w, then v = w. -/
  eval_det : ∀ e x v w, eval_rel e x v → eval_rel e x w → v = w
  /-- Pairing: encode two values as one. -/
  pair : Prog → Prog → Prog
  /-- First projection. -/
  fst : Prog → Prog
  /-- Second projection. -/
  snd : Prog → Prog
  /-- Pair-fst law. -/
  pair_fst : ∀ a b, fst (pair a b) = a
  /-- Pair-snd law. -/
  pair_snd : ∀ a b, snd (pair a b) = b
  /-- S-m-n theorem: program specialization.
      smn e x is a program that on input y computes what e computes on
      pair(x, y). This is the naming-level analogue of currying:
      smn : (A × B → C) → A → (B → C). -/
  smn : Prog → Prog → Prog
  /-- S-m-n specification. -/
  smn_spec : ∀ e x y v, eval_rel (smn e x) y v ↔ eval_rel e (pair x y) v
  /-- Diagonal closure: for any program e_f, there exists a program
      (diag_closure e_f) that computes the function
        g(x, y) = φ_{f(smn(x,x))}(y)
      where f is the function computed by e_f.

      This says the programming language is closed under the specific
      composition needed for the recursion theorem's diagonal construction.
      It is a CLOSURE PROPERTY of the language (the language can express
      self-referential composition), not the recursion theorem itself.

      In categorical terms: this is the existence of the morphism
      selfApp ≫ f composed with the reflexive structure. -/
  diag_closure : Prog → Prog
  /-- Diagonal closure specification. -/
  diag_closure_spec : ∀ e_f x y v,
    eval_rel (diag_closure e_f) (pair x y) v ↔
    ∃ idx, eval_rel e_f (smn x x) idx ∧ eval_rel idx y v

variable {Prog : Type u} [NamingSystem Prog]
open NamingSystem

/-- The diagonal construction: given a program index e_f for a total
    function f, construct the fixed-point index.

    n = smn(e, e) where e = diag_closure(e_f).

    This is the naming-level analogue of:
      omega(f) = reflexiveCurry(selfApp ≫ f)
    from ConstructiveOmega.lean. The structural parallel:
    - diag_closure(e_f) plays the role of cur(selfApp ≫ f)
    - smn(e, e) plays the role of cur(...) ≫ fwd (applying the iso) -/
def fixedPointIndex (e_f : Prog) : Prog :=
  smn (diag_closure e_f) (diag_closure e_f)

/-- **The recursion theorem at axiom level ∅.**

    Given a program index e_f and any value fn that e_f produces on
    input n (where n = fixedPointIndex e_f), programs n and fn compute
    the same partial function: for all y and v,

      φ_n(y) = v  ↔  φ_{fn}(y) = v

    The proof is purely equational:
    1. φ_n(y) = φ_{smn(e,e)}(y)           — by definition of n
    2.        = φ_e(pair(e, y))            — by s-m-n
    3.        = φ_{f(smn(e,e))}(y)         — by diagonal closure
    4.        = φ_{f(n)}(y)                — by definition of n
    5.        = φ_{fn}(y)                  — since fn = f(n)

    Each step is a direct application of the axioms. No case analysis,
    no excluded middle, no choice principle.

    **Axiom profile: ∅.** -/
theorem recursion_theorem (e_f : Prog)
    (fn : Prog) (hfn : eval_rel e_f (fixedPointIndex e_f) fn) :
    ∀ y v, eval_rel (fixedPointIndex e_f) y v ↔ eval_rel fn y v := by
  intro y v
  unfold fixedPointIndex
  constructor
  · intro h
    -- Step 1: smn(e, e) on y  ↔  e on pair(e, y)
    have h1 := (smn_spec (diag_closure e_f) (diag_closure e_f) y v).mp h
    -- Step 2: e on pair(e, y)  ↔  ∃ idx, e_f on smn(e,e) = idx ∧ idx on y = v
    have h2 := (diag_closure_spec e_f (diag_closure e_f) y v).mp h1
    -- Step 3: extract idx, show idx = fn by determinism
    obtain ⟨idx, h_idx, h_eval⟩ := h2
    have h_eq := eval_det e_f _ idx fn h_idx hfn
    subst h_eq
    exact h_eval
  · intro h
    -- Reverse: build the chain backwards
    have h2 : ∃ idx, eval_rel e_f (smn (diag_closure e_f) (diag_closure e_f)) idx ∧
                      eval_rel idx y v := ⟨fn, hfn, h⟩
    have h1 := (diag_closure_spec e_f (diag_closure e_f) y v).mpr h2
    exact (smn_spec (diag_closure e_f) (diag_closure e_f) y v).mpr h1

/-- **Traditional formulation**: if f is total computable (every input
    produces a value), then there exists a fixed-point index n and a
    value fn = f(n) such that φ_n ≃ φ_{fn}.

    This extracts the existential witness from the totality hypothesis.
    Still at axiom level ∅ — the witness is computed, not chosen. -/
theorem recursion_theorem_traditional (e_f : Prog)
    (hf_total : ∀ x, ∃ v, eval_rel e_f x v) :
    ∃ n fn, eval_rel e_f n fn ∧ (∀ y v, eval_rel n y v ↔ eval_rel fn y v) := by
  let n := fixedPointIndex e_f
  obtain ⟨fn, hfn⟩ := hf_total n
  exact ⟨n, fn, hfn, recursion_theorem e_f fn hfn⟩

-- ============================================================
-- Axiom verification
-- ============================================================

#print axioms fixedPointIndex
#print axioms recursion_theorem
#print axioms recursion_theorem_traditional
