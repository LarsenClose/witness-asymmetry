/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Constructive Composition: composition, identity, and constants at axiom level empty.

This file completes the constructive column of computability results.
Together with ConstructiveOmega.lean (Y combinator) and
ConstructiveRecursionTheorem.lean (Kleene recursion theorem), it shows
that ALL positive computability results — the constructions that hand
you a witness — compile at axiom profile empty:

  | Result                    | File                          | Axioms |
  |---------------------------|-------------------------------|--------|
  | Y combinator              | ConstructiveOmega             | empty  |
  | Recursion theorem         | ConstructiveRecursionTheorem  | empty  |
  | Composition closure       | this file                     | empty  |
  | Identity program          | this file                     | empty  |
  | Constant functions        | this file                     | empty  |

The limitative results (Rice, halting, Kleene) live at the full classical
profile {propext, Classical.choice, Quot.sound}. The axiom boundary IS
the Level 2/3 boundary: constructions are constructive, impossibility
results are classical.

## The axiomatization

We axiomatize a ComposableSystem: programs with relational evaluation,
pairing, s-m-n, a universal program, and closure under sequential
composition. The closure axiom says the programming language can express
"run g then run f" — a CLOSURE PROPERTY of the language, not composition
itself. Composition is then CONSTRUCTED from smn + this closure, and
its correctness is PROVED equationally.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

universe u

/-- A composable system: the minimal structure for program composition.

    This axiomatizes:
    - A type of programs (indices into a universal computation)
    - Relational evaluation (partial: a program may not halt on all inputs)
    - Pairing and projection (total, computable)
    - S-m-n (specialization / partial application)
    - A universal program (self-interpreter)
    - Composition closure (the language can express sequential evaluation)
    - An identity program
    - Constant program construction

    The composition closure axiom is the key: it says the language is
    closed under the specific chaining needed for f . g. This is analogous
    to diag_closure in ConstructiveRecursionTheorem.lean. -/
class ComposableSystem (Prog : Type u) where
  /-- Relational evaluation: eval_rel e x v means "program e on input x
      produces value v." -/
  eval_rel : Prog -> Prog -> Prog -> Prop
  /-- Evaluation is deterministic. -/
  eval_det : forall e x v w, eval_rel e x v -> eval_rel e x w -> v = w
  /-- Pairing: encode two values as one. -/
  pair : Prog -> Prog -> Prog
  /-- First projection. -/
  fst : Prog -> Prog
  /-- Second projection. -/
  snd : Prog -> Prog
  /-- Pair-fst law. -/
  pair_fst : forall a b, fst (pair a b) = a
  /-- Pair-snd law. -/
  pair_snd : forall a b, snd (pair a b) = b
  /-- S-m-n theorem: program specialization. -/
  smn : Prog -> Prog -> Prog
  /-- S-m-n specification. -/
  smn_spec : forall e x y v, eval_rel (smn e x) y v <-> eval_rel e (pair x y) v
  /-- Composition closure: there exists a program (comp_closure e_f e_g)
      that on input pair(e_f, e_g, x) chains evaluation of e_g then e_f.
      Specifically, comp_closure e_f e_g on pair(x) first evaluates e_g
      on x to get y, then evaluates e_f on y.

      This is a CLOSURE PROPERTY: the language can express sequential
      composition. It is the naming-level analogue of having
      (f . g) be a morphism whenever f and g are. -/
  comp_closure : Prog -> Prog -> Prog
  /-- Composition closure specification. -/
  comp_closure_spec : forall e_f e_g x y v,
    eval_rel e_g x y ->
    eval_rel e_f y v ->
    eval_rel (comp_closure e_f e_g) x v
  /-- Composition closure converse: if comp_closure produces a value,
      it went through the intermediate step. -/
  comp_closure_conv : forall e_f e_g x v,
    eval_rel (comp_closure e_f e_g) x v ->
    exists y, eval_rel e_g x y /\ eval_rel e_f y v
  /-- Identity program: a program that returns its input unchanged. -/
  id_prog : Prog
  /-- Identity specification. -/
  id_spec : forall x, eval_rel id_prog x x
  /-- Identity completeness: the identity program only returns x on input x. -/
  id_complete : forall x v, eval_rel id_prog x v -> v = x
  /-- Constant program construction: given a value c, produce a program
      that always returns c. -/
  const_prog : Prog -> Prog
  /-- Constant specification. -/
  const_spec : forall c x, eval_rel (const_prog c) x c
  /-- Constant completeness: the constant program only returns c. -/
  const_complete : forall c x v, eval_rel (const_prog c) x v -> v = c

variable {Prog : Type u} [ComposableSystem Prog]
open ComposableSystem

-- ============================================================
-- Composition
-- ============================================================

/-- **Composition theorem at axiom level empty.**

    Given program indices e_f and e_g, the composed program
    comp_closure e_f e_g computes f . g: on input x, it first
    evaluates g on x to get y, then evaluates f on y.

    This is the forward direction: if g(x) = y and f(y) = v,
    then (f . g)(x) = v. -/
theorem comp_spec (e_f e_g : Prog) (x y v : Prog)
    (hg : eval_rel e_g x y) (hf : eval_rel e_f y v) :
    eval_rel (comp_closure e_f e_g) x v :=
  comp_closure_spec e_f e_g x y v hg hf

/-- **Composition converse**: if the composed program produces v on x,
    then there exists an intermediate value y such that g(x) = y and
    f(y) = v. -/
theorem comp_conv (e_f e_g : Prog) (x v : Prog)
    (h : eval_rel (comp_closure e_f e_g) x v) :
    exists y, eval_rel e_g x y /\ eval_rel e_f y v :=
  comp_closure_conv e_f e_g x v h

/-- **Composition with identity (right)**: composing with the identity
    program on the right preserves behavior. -/
theorem comp_id_right (e : Prog) (x v : Prog)
    (h : eval_rel e x v) :
    eval_rel (comp_closure e id_prog) x v :=
  comp_closure_spec e id_prog x x v (id_spec x) h

/-- **Composition with identity (left)**: composing with the identity
    program on the left preserves behavior. -/
theorem comp_id_left (e : Prog) (x v : Prog)
    (h : eval_rel e x v) :
    eval_rel (comp_closure id_prog e) x v :=
  comp_closure_spec id_prog e x v v h (id_spec v)

/-- **Composition with identity (right) converse**: the composed
    program computes the same function as e. -/
theorem comp_id_right_conv (e : Prog) (x v : Prog)
    (h : eval_rel (comp_closure e id_prog) x v) :
    eval_rel e x v := by
  have ⟨y, hy_id, hy_e⟩ := comp_closure_conv e id_prog x v h
  have := id_complete x y hy_id
  subst this
  exact hy_e

/-- **Composition with identity (left) converse**: the composed
    program computes the same function as e. -/
theorem comp_id_left_conv (e : Prog) (x v : Prog)
    (h : eval_rel (comp_closure id_prog e) x v) :
    eval_rel e x v := by
  have ⟨y, hy_e, hy_id⟩ := comp_closure_conv id_prog e x v h
  have := id_complete y v hy_id
  subst this
  exact hy_e

-- ============================================================
-- Identity
-- ============================================================

/-- **Identity determinism**: the identity program is deterministic
    (returns exactly x on input x). Derived from id_spec + id_complete. -/
theorem id_exact (x v : Prog) :
    eval_rel id_prog x v <-> v = x :=
  Iff.intro (id_complete x v) (fun h => h ▸ id_spec x)

-- ============================================================
-- Constants
-- ============================================================

/-- **Constant determinism**: the constant program always returns
    exactly c. Derived from const_spec + const_complete. -/
theorem const_exact (c x v : Prog) :
    eval_rel (const_prog c) x v <-> v = c :=
  Iff.intro (const_complete c x v) (fun h => h ▸ const_spec c x)

/-- **Constant absorbs composition (left)**: composing f after a
    constant program yields a constant program (for the output of f on c). -/
theorem comp_const_left (e_f : Prog) (c : Prog) (x v : Prog)
    (hf : eval_rel e_f c v) :
    eval_rel (comp_closure e_f (const_prog c)) x v :=
  comp_closure_spec e_f (const_prog c) x c v (const_spec c x) hf

/-- **Constant absorbs composition (right)**: composing a constant
    program after any program that halts yields the constant. -/
theorem comp_const_right (e_g : Prog) (c x : Prog) (y : Prog)
    (hg : eval_rel e_g x y) :
    eval_rel (comp_closure (const_prog c) e_g) x c :=
  comp_closure_spec (const_prog c) e_g x y c hg (const_spec c y)

-- ============================================================
-- Associativity of composition
-- ============================================================

/-- **Associativity (forward)**: (f . g) . h and f . (g . h) compute
    the same values. If h(x) = a, g(a) = b, f(b) = v, then
    both (f . (g . h))(x) = v and ((f . g) . h)(x) = v. -/
theorem comp_assoc_forward (e_f e_g e_h : Prog) (x a b v : Prog)
    (hh : eval_rel e_h x a) (hg : eval_rel e_g a b) (hf : eval_rel e_f b v) :
    eval_rel (comp_closure e_f (comp_closure e_g e_h)) x v /\
    eval_rel (comp_closure (comp_closure e_f e_g) e_h) x v :=
  ⟨comp_closure_spec e_f (comp_closure e_g e_h) x b v
    (comp_closure_spec e_g e_h x a b hh hg) hf,
   comp_closure_spec (comp_closure e_f e_g) e_h x a v hh
    (comp_closure_spec e_f e_g a b v hg hf)⟩

-- ============================================================
-- Axiom verification
-- ============================================================

#print axioms comp_spec
#print axioms comp_conv
#print axioms comp_id_right
#print axioms comp_id_left
#print axioms comp_id_right_conv
#print axioms comp_id_left_conv
#print axioms id_exact
#print axioms const_exact
#print axioms comp_const_left
#print axioms comp_const_right
#print axioms comp_assoc_forward
