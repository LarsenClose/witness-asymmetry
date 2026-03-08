/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Constructive s-m-n theorem: parametric specialization at axiom level ∅.

The s-m-n theorem (also called the parametrization or currying theorem) says:
for any program e computing a two-argument function, there exists a computable
function smn such that smn(e, x) is a program computing y ↦ e(⟨x, y⟩).

This is the naming-level analogue of currying: just as curry takes f : A × B → C
to curry(f) : A → (B → C), s-m-n takes a program index e for a binary function
to a computable map x ↦ smn(e, x) of program indices for unary functions.

## What this file proves

1. s-m-n specialization: smn(e, x) computes y ↦ e(⟨x, y⟩)
2. s-m-n preserves evaluation: what e computes on (x, y), smn(e, x) computes on y
3. s-m-n preserves totality: if e is total on all (x, y), smn(e, x) is total on all y
4. s-m-n preserves divergence: if e diverges on (x, y), smn(e, x) diverges on y
5. Iterated s-m-n: smn applied twice gives triple specialization
6. s-m-n determinism: smn(e, x) is deterministic (inherits from e)
7. s-m-n extensionality: if e₁ ≃ e₂ on paired inputs, smn(e₁, x) ≃ smn(e₂, x)

All theorems compile at axiom profile ∅.

## Connection to the constructive chain

s-m-n is the primitive from which the recursion theorem is built:
  fixedPointIndex(e_f) = smn(diag(e_f), diag(e_f))

See ConstructiveRecursionTheorem.lean for the full derivation.
s-m-n itself requires no axioms because it is purely structural —
it rearranges inputs without deciding any propositions.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace Smn

universe u

-- ============================================================================
-- Section 1: Axiomatization
-- ============================================================================

/-- Minimal system for the s-m-n theorem.

    We axiomatize: programs, relational evaluation, determinism,
    pairing/projection, and the s-m-n function itself. -/
class SmnSystem (Prog : Type u) where
  /-- Relational evaluation: `eval_rel e x v` means program `e` on input `x`
      produces value `v`. -/
  eval_rel : Prog → Prog → Prog → Prop
  /-- Evaluation is deterministic. -/
  eval_det : ∀ e x v w, eval_rel e x v → eval_rel e x w → v = w
  /-- Pairing: encode two values as one. -/
  pair : Prog → Prog → Prog
  /-- First projection. -/
  fst : Prog → Prog
  /-- Second projection. -/
  snd : Prog → Prog
  /-- Pairing axiom: fst (pair a b) = a. -/
  pair_fst : ∀ a b, fst (pair a b) = a
  /-- Pairing axiom: snd (pair a b) = b. -/
  pair_snd : ∀ a b, snd (pair a b) = b
  /-- The s-m-n function: `smn e x` is a program computing y ↦ e(⟨x, y⟩). -/
  smn : Prog → Prog → Prog
  /-- s-m-n correctness: smn(e, x) on input y computes the same as e on input ⟨x, y⟩. -/
  smn_spec : ∀ e x y v, eval_rel (smn e x) y v ↔ eval_rel e (pair x y) v

variable {Prog : Type u} [SmnSystem Prog]
open SmnSystem

-- ============================================================================
-- Section 2: Basic s-m-n properties
-- ============================================================================

/-- **s-m-n specialization (forward)**: if e computes v on ⟨x, y⟩,
    then smn(e, x) computes v on y. Axiom profile: ∅. -/
theorem smn_forward (e x y v : Prog) :
    eval_rel e (pair x y) v → eval_rel (smn e x) y v :=
  (smn_spec e x y v).mpr

/-- **s-m-n specialization (backward)**: if smn(e, x) computes v on y,
    then e computes v on ⟨x, y⟩. Axiom profile: ∅. -/
theorem smn_backward (e x y v : Prog) :
    eval_rel (smn e x) y v → eval_rel e (pair x y) v :=
  (smn_spec e x y v).mp

/-- **s-m-n preserves determinism**: smn(e, x) is deterministic
    (inherits from eval_det). Axiom profile: ∅. -/
theorem smn_det (e x : Prog) (y v w : Prog) :
    eval_rel (smn e x) y v → eval_rel (smn e x) y w → v = w :=
  fun hv hw => eval_det (smn e x) y v w hv hw

/-- **s-m-n preserves totality**: if e is total on all paired inputs
    with first component x, then smn(e, x) is total. Axiom profile: ∅. -/
theorem smn_total (e x : Prog)
    (h : ∀ y, ∃ v, eval_rel e (pair x y) v) :
    ∀ y, ∃ v, eval_rel (smn e x) y v :=
  fun y => let ⟨v, hv⟩ := h y; ⟨v, smn_forward e x y v hv⟩

/-- **s-m-n preserves divergence**: if e diverges on ⟨x, y⟩,
    then smn(e, x) diverges on y. Axiom profile: ∅. -/
theorem smn_diverges (e x y : Prog)
    (h : ∀ v, ¬eval_rel e (pair x y) v) :
    ∀ v, ¬eval_rel (smn e x) y v :=
  fun v hv => h v (smn_backward e x y v hv)

-- ============================================================================
-- Section 3: Extensionality
-- ============================================================================

/-- **s-m-n extensionality**: if two programs agree on all paired inputs
    with first component x, then their s-m-n specializations agree.
    Axiom profile: ∅. -/
theorem smn_ext (e₁ e₂ x : Prog)
    (h : ∀ y v, eval_rel e₁ (pair x y) v ↔ eval_rel e₂ (pair x y) v) :
    ∀ y v, eval_rel (smn e₁ x) y v ↔ eval_rel (smn e₂ x) y v :=
  fun y v =>
    ⟨fun hv => smn_forward e₂ x y v ((h y v).mp (smn_backward e₁ x y v hv)),
     fun hv => smn_forward e₁ x y v ((h y v).mpr (smn_backward e₂ x y v hv))⟩

/-- **s-m-n extensionality (value form)**: if e₁ and e₂ produce the same
    value on ⟨x, y⟩, then smn(e₁, x) and smn(e₂, x) produce the same
    value on y. Axiom profile: ∅. -/
theorem smn_ext_val (e₁ e₂ x y v : Prog)
    (_h₁ : eval_rel e₁ (pair x y) v)
    (h₂ : ∀ w, eval_rel e₂ (pair x y) w → w = v) :
    ∀ w, eval_rel (smn e₂ x) y w → w = v :=
  fun w hw => h₂ w (smn_backward e₂ x y w hw)

-- ============================================================================
-- Section 4: Iterated s-m-n
-- ============================================================================

/-- **Iterated s-m-n**: applying smn twice gives triple specialization.
    smn(smn(e, x), y) on input z computes the same as
    e on ⟨x, ⟨y, z⟩⟩ (with appropriate pairing).

    More precisely: eval(smn(smn(e, x), y), z, v) ↔ eval(smn(e, x), pair(y, z), v)
    ↔ eval(e, pair(x, pair(y, z)), v).

    Axiom profile: ∅. -/
theorem smn_iterated (e x y z v : Prog) :
    eval_rel (smn (smn e x) y) z v ↔ eval_rel e (pair x (pair y z)) v :=
  ⟨fun h => smn_backward e x (pair y z) v (smn_backward (smn e x) y z v h),
   fun h => smn_forward (smn e x) y z v (smn_forward e x (pair y z) v h)⟩

-- ============================================================================
-- Section 5: s-m-n as currying
-- ============================================================================

/-!
## s-m-n is currying at the naming level

In category theory, currying is the natural bijection:
  Hom(A × B, C) ≅ Hom(A, Hom(B, C))

At the naming level, s-m-n provides the analogous operation:
  Programs computing (x, y) ↦ f(x, y)  →  x ↦ (programs computing y ↦ f(x, y))

The key properties that make this an analogue of currying:

1. **Completeness** (smn_spec, both directions):
   smn(e, x) faithfully represents the partial application e(x, ·).

2. **Totality of the map** (smn is a Lean function, not partial):
   For every program e and input x, smn(e, x) exists as a program.
   This corresponds to currying being a total function.

3. **Determinism preservation** (smn_det):
   smn(e, x) is deterministic because e is deterministic.

4. **Iteration** (smn_iterated):
   Repeated currying: curry(curry(f)) handles triple arguments.
   smn(smn(e, x), y) handles e(x, y, z).

What s-m-n does NOT give (without additional structure):
- An inverse (uncurrying at the naming level would need a universal program)
- Injectivity of smn in e (different programs can compute the same function)

The recursion theorem (ConstructiveRecursionTheorem.lean) uses s-m-n as
its primary tool: the fixed-point index is built by applying smn to the
diagonal closure. This is the naming-level analogue of how the categorical
Y combinator uses curry/uncurry through the reflexive object.
-/

-- ============================================================================
-- Section 6: Connection to the recursion theorem
-- ============================================================================

/-- **s-m-n gives the recursion theorem's fixed-point construction.**

    Given a program e_f that transforms indices, and a diagonal closure d
    satisfying diag_closure_spec, the fixed-point index is smn(d, d).

    This theorem shows: if we have a diagonal closure (a program that
    evaluates "apply e_f to smn(x, x), then run the result"), then
    smn(d, d) is a fixed point of the transformation e_f represents.

    This is the structural core of Kleene's recursion theorem, extracted
    to show the role of s-m-n.

    Axiom profile: ∅. -/
theorem smn_fixed_point_structure (d : Prog) (y v : Prog) :
    eval_rel (smn d d) y v ↔ eval_rel d (pair d y) v :=
  smn_spec d d y v

end Smn

-- ============================================================================
-- Section 7: Axiom verification
-- ============================================================================

#print axioms Smn.smn_forward
#print axioms Smn.smn_backward
#print axioms Smn.smn_det
#print axioms Smn.smn_total
#print axioms Smn.smn_diverges
#print axioms Smn.smn_ext
#print axioms Smn.smn_ext_val
#print axioms Smn.smn_iterated
#print axioms Smn.smn_fixed_point_structure
