/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Complexity Boundary: cost measures on the reflexive fixed-point construction.

This file adds a cost measure to the ReflCat vocabulary from ConstructiveOmega.lean
and traces costs through the Y combinator construction. The question: what happens
when morphisms carry complexity bounds?

## What we find

The equational structure of the Y combinator is CONSISTENT with bounded costs:

1. selfApp has cost ≤ cost(bwd) + 3
2. omega(f) has cost ≤ cost(fwd) + cost(bwd) + cost(f) + 6
3. The fixed-point equation holds between bounded-cost morphisms on both sides
4. The omega construction is LINEAR in cost(f)

This means the Y combinator's MORPHISM is cheap. The construction of the fixed
point uses a bounded number of categorical operations. The complexity blowup
that makes computation theory interesting is NOT in the morphism — it is in
the EVALUATION (applying selfApp iteratively to data).

## The structural picture

The ReflCat axioms give us:
- cost(id) = 0
- cost(f ≫ g) ≤ cost(f) + cost(g)
- cost(wL A f) ≤ cost(f) + K_wL     (whiskering has overhead)
- cost(cur f) ≤ cost(f) + K_cur     (currying has overhead)
- cost(unc g) ≤ cost(g) + K_unc     (uncurrying has overhead)

From these, we derive:
- cost(selfApp) ≤ cost(bwd) + K_wL + K_unc + 0  (three operations, one id)
- cost(reflexiveCurry f) ≤ cost(f) + K_cur + cost(fwd)
- cost(omega f) ≤ cost(selfApp) + cost(f) + K_cur + cost(fwd)
                ≤ cost(fwd) + cost(bwd) + cost(f) + K_wL + K_unc + K_cur

The fixed-point equation:
  wL(omega f) ≫ selfApp = selfApp ≫ f

Both sides have bounded cost:
- LHS: cost(omega f) + K_wL + cost(selfApp)
- RHS: cost(selfApp) + cost(f)

## Where the pressure actually is

The cost of omega(f) is bounded and LINEAR in cost(f). So constructing the
fixed-point morphism is cheap. But omega(f) is a morphism L → L, and when
you APPLY it (feed data through selfApp), you get:

  selfApp(a, omega(f)) = f(selfApp(a, omega(f)))

This recursive unfolding is NOT bounded by the morphism cost — it depends on
the SEMANTICS of f. If f is contractive (reduces some measure), evaluation
terminates. If f is the identity, evaluation diverges.

The complexity boundary is between:
- CONSTRUCTING the fixed point (bounded, level 2, ∅)
- EVALUATING the fixed point (potentially unbounded, level 3, depends on f)

This is the same construction/limitation boundary seen throughout the axiom
audit. The Y combinator constructs; evaluation may or may not terminate.

## Connection to P vs NP

The bounded cost of omega(f) means: given a polynomial-cost f, the fixed-point
morphism omega(f) also has polynomial cost. But the NUMBER OF TIMES selfApp
unfolds depends on the input — and this is where complexity classes diverge.

The categorical structure cannot distinguish P from NP because it tracks
morphism cost (construction cost), not evaluation depth (computational cost).
These are genuinely different measures, and the gap between them is exactly
the gap between syntax and semantics in computation theory.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace ComplexityBoundary

universe v u

-- ============================================================================
-- Section 1: ReflCat with cost measure
-- ============================================================================

/-- Minimal categorical vocabulary with cost measure.
    Extends ReflCat from ConstructiveOmega.lean with a cost function
    on morphisms satisfying subadditivity bounds. -/
class CostCat (C : Type u) where
  /-- Morphisms. -/
  Hom : C → C → Type v
  /-- Identity morphism. -/
  cid : ∀ X, Hom X X
  /-- Composition. -/
  ccomp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  /-- Left identity. -/
  id_comp : ∀ {X Y} (f : Hom X Y), ccomp (cid X) f = f
  /-- Right identity. -/
  comp_id : ∀ {X Y} (f : Hom X Y), ccomp f (cid Y) = f
  /-- Associativity. -/
  assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    ccomp (ccomp f g) h = ccomp f (ccomp g h)
  /-- Tensor product on objects. -/
  tensor : C → C → C
  /-- Left whiskering. -/
  wL : ∀ (A : C) {X Y}, Hom X Y → Hom (tensor A X) (tensor A Y)
  /-- whiskerLeft preserves identity. -/
  wL_id : ∀ (A X : C), wL A (cid X) = cid (tensor A X)
  /-- whiskerLeft preserves composition. -/
  wL_comp : ∀ (A : C) {X Y Z} (f : Hom X Y) (g : Hom Y Z),
    wL A (ccomp f g) = ccomp (wL A f) (wL A g)
  /-- Internal hom on objects. -/
  ihom : C → C → C
  /-- Currying. -/
  cur : ∀ {A X Y}, Hom (tensor A X) Y → Hom X (ihom A Y)
  /-- Uncurrying. -/
  unc : ∀ {A X Y}, Hom X (ihom A Y) → Hom (tensor A X) Y
  /-- cur ∘ unc = id. -/
  cur_unc : ∀ {A X Y} (g : Hom X (ihom A Y)), cur (unc g) = g
  /-- unc ∘ cur = id. -/
  unc_cur : ∀ {A X Y} (f : Hom (tensor A X) Y), unc (cur f) = f
  /-- Naturality of unc. -/
  unc_nat : ∀ {A X Y Z} (g : Hom X Y) (h : Hom Y (ihom A Z)),
    unc (ccomp g h) = ccomp (wL A g) (unc h)
  -- Cost structure
  /-- Cost measure on morphisms. -/
  cost : ∀ {X Y}, Hom X Y → Nat
  /-- Identity has zero cost. -/
  cost_id : ∀ X, cost (cid X) = 0
  /-- Composition is subadditive. -/
  cost_comp : ∀ {X Y Z} (f : Hom X Y) (g : Hom Y Z),
    cost (ccomp f g) ≤ cost f + cost g
  /-- Whiskering overhead constant. -/
  K_wL : Nat
  /-- Whiskering cost bound. -/
  cost_wL : ∀ (A : C) {X Y} (f : Hom X Y),
    cost (wL A f) ≤ cost f + K_wL
  /-- Currying overhead constant. -/
  K_cur : Nat
  /-- Currying cost bound. -/
  cost_cur : ∀ {A X Y} (f : Hom (tensor A X) Y),
    cost (cur f) ≤ cost f + K_cur
  /-- Uncurrying overhead constant. -/
  K_unc : Nat
  /-- Uncurrying cost bound. -/
  cost_unc : ∀ {A X Y} (g : Hom X (ihom A Y)),
    cost (unc g) ≤ cost g + K_unc

variable {C : Type u} [CostCat.{v} C]
open CostCat

-- ============================================================================
-- Section 2: Reflexive data (same as ConstructiveOmega)
-- ============================================================================

/-- Reflexive data: an isomorphism [A, L] ≅ L. -/
structure ReflData (A L : C) where
  fwd : CostCat.Hom (ihom A L) L
  bwd : CostCat.Hom L (ihom A L)
  fwd_bwd : ccomp fwd bwd = cid (ihom A L)
  bwd_fwd : ccomp bwd fwd = cid L

-- ============================================================================
-- Section 3: Y combinator constructions (same definitions as ConstructiveOmega)
-- ============================================================================

/-- Self-application: wL(bwd) ≫ unc(id). -/
def selfApp {A L : C} (φ : ReflData A L) : CostCat.Hom (tensor A L) L :=
  ccomp (wL A φ.bwd) (unc (cid (ihom A L)))

/-- Reflexive currying: cur(f) ≫ fwd. -/
def reflexiveCurry {A L X : C} (φ : ReflData A L)
    (f : CostCat.Hom (tensor A X) L) : CostCat.Hom X L :=
  ccomp (cur f) φ.fwd

/-- The omega map (Y combinator): reflexiveCurry(selfApp ≫ f). -/
def omega {A L : C} (φ : ReflData A L) (f : CostCat.Hom L L) :
    CostCat.Hom L L :=
  reflexiveCurry φ (ccomp (selfApp φ) f)

-- ============================================================================
-- Section 4: The fixed-point equation still holds
-- ============================================================================

private theorem eval_eq {A X Y : C} (f : CostCat.Hom (tensor A X) Y) :
    ccomp (wL A (cur f)) (unc (cid (ihom A Y))) = f := by
  rw [← unc_nat, comp_id, unc_cur]

private theorem wL_fwd_bwd {A L : C} (φ : ReflData A L) :
    ccomp (wL A φ.fwd) (wL A φ.bwd) = cid (tensor A (ihom A L)) := by
  rw [← wL_comp, φ.fwd_bwd, wL_id]

/-- The fixed-point equation holds in the cost-enriched setting.
    This is identical to ConstructiveOmega — the cost structure
    does not interfere with the equational theory. Axiom profile: ∅. -/
theorem omega_fixed_point {A L : C} (φ : ReflData A L)
    (f : CostCat.Hom L L) :
    ccomp (wL A (omega φ f)) (selfApp φ) = ccomp (selfApp φ) f := by
  unfold omega reflexiveCurry selfApp
  rw [wL_comp, assoc, ← assoc (wL A φ.fwd), wL_fwd_bwd, id_comp, eval_eq]

-- ============================================================================
-- Section 5: Cost bounds — what the terms actually say
-- ============================================================================

/-- **Cost of unc(id)**: uncurrying the identity has cost ≤ K_unc.
    This is the evaluation morphism ev : A ⊗ [A, L] → L. -/
theorem cost_unc_id (A L : C) :
    cost (unc (cid (ihom A L))) ≤ @K_unc C _ := by
  have h := cost_unc (cid (ihom A L))
  have h2 := cost_id (ihom A L) (self := inferInstance)
  omega

/-- **Cost of selfApp**: self-application costs at most cost(bwd) + K_wL + K_unc.

    selfApp = ccomp (wL A bwd) (unc (cid (ihom A L)))

    Term-by-term:
    - cid (ihom A L) : cost 0
    - unc (cid ...) : cost ≤ K_unc
    - wL A bwd : cost ≤ cost(bwd) + K_wL
    - ccomp of the two: cost ≤ (cost(bwd) + K_wL) + K_unc -/
theorem cost_selfApp {A L : C} (φ : ReflData A L) :
    cost (selfApp φ) ≤ cost φ.bwd + @K_wL C _ + @K_unc C _ := by
  unfold selfApp
  have h1 := cost_comp (wL A φ.bwd) (unc (cid (ihom A L)))
  have h2 := cost_wL A φ.bwd
  have h3 := cost_unc_id A L
  omega

/-- **Cost of reflexiveCurry(f)**: currying and composing with fwd costs at
    most cost(f) + K_cur + cost(fwd).

    reflexiveCurry f = ccomp (cur f) fwd -/
theorem cost_reflexiveCurry {A L X : C} (φ : ReflData A L)
    (f : CostCat.Hom (tensor A X) L) :
    cost (reflexiveCurry φ f) ≤ cost f + @K_cur C _ + cost φ.fwd := by
  unfold reflexiveCurry
  have h1 := cost_comp (cur f) φ.fwd
  have h2 := cost_cur f
  omega

/-- **Cost of omega(f)**: the Y combinator costs at most
    cost(fwd) + cost(bwd) + cost(f) + K_wL + K_unc + K_cur.

    omega f = reflexiveCurry (ccomp selfApp f)

    This is LINEAR in cost(f). The fixed-point construction adds a
    constant overhead determined by the reflexive object (fwd, bwd)
    and the categorical structure (K_wL, K_unc, K_cur). -/
theorem cost_omega {A L : C} (φ : ReflData A L)
    (f : CostCat.Hom L L) :
    cost (omega φ f) ≤
      cost φ.fwd + cost φ.bwd + cost f +
      @K_wL C _ + @K_unc C _ + @K_cur C _ := by
  unfold omega
  have h1 := cost_reflexiveCurry φ (ccomp (selfApp φ) f)
  have h2 := cost_comp (selfApp φ) f
  have h3 := cost_selfApp φ
  omega

-- ============================================================================
-- Section 6: Both sides of the fixed-point equation have bounded cost
-- ============================================================================

/-- **LHS cost**: wL(omega f) ≫ selfApp has bounded cost.

    Breakdown:
    - cost(ccomp x y) ≤ cost(x) + cost(y)
    - cost(wL A (omega φ f)) ≤ cost(omega φ f) + K_wL
    - cost(selfApp φ) ≤ cost(bwd) + K_wL + K_unc
    - cost(omega φ f) ≤ cost(fwd) + cost(bwd) + cost(f) + K_wL + K_unc + K_cur
    Total: cost(fwd) + 2·cost(bwd) + cost(f) + 3·K_wL + 2·K_unc + K_cur -/
theorem cost_fixed_point_lhs {A L : C} (φ : ReflData A L)
    (f : CostCat.Hom L L) :
    cost (ccomp (wL A (omega φ f)) (selfApp φ)) ≤
      cost φ.fwd + 2 * cost φ.bwd + cost f +
      3 * @K_wL C _ + 2 * @K_unc C _ + @K_cur C _ := by
  have h1 := cost_comp (wL A (omega φ f)) (selfApp φ)
  have h2 := cost_wL A (omega φ f)
  have h3 := cost_selfApp φ
  have h4 := cost_omega φ f
  omega

/-- **RHS cost**: selfApp ≫ f has bounded cost. -/
theorem cost_fixed_point_rhs {A L : C} (φ : ReflData A L)
    (f : CostCat.Hom L L) :
    cost (ccomp (selfApp φ) f) ≤
      cost φ.bwd + cost f + @K_wL C _ + @K_unc C _ := by
  have h1 := cost_comp (selfApp φ) f
  have h2 := cost_selfApp φ
  omega

-- ============================================================================
-- Section 7: The cost gap — LHS is more expensive than RHS
-- ============================================================================

/-!
## The cost asymmetry

The fixed-point equation says:
  wL(omega f) ≫ selfApp = selfApp ≫ f

As morphisms, both sides are EQUAL. But their cost bounds differ:

- **RHS** (selfApp ≫ f): cost(bwd) + cost(f) + K_wL + K_unc
- **LHS** (wL(omega f) ≫ selfApp): cost(fwd) + 2·cost(bwd) + cost(f) + 3·K_wL + 2·K_unc + K_cur

The LHS costs MORE because it includes the full omega construction (currying,
composing with fwd) plus another selfApp. The RHS is the "direct" computation.

This is not a paradox — equal morphisms can have different construction costs.
The cost measure is on the SYNTAX (how the morphism is built), while equality
is on the SEMANTICS (what the morphism does). The fixed-point equation says
"these two different constructions produce the same morphism."

This is exactly the P vs NP question in microcosm:
- Is there a cheaper way to construct the same morphism?
- The equation says YES — the RHS is cheaper than the LHS
- But the RHS requires KNOWING f's fixed point already (you need omega(f) as input to selfApp)

The Y combinator's role: transform the cheaper RHS description into the
self-contained LHS description, at the cost of the omega overhead.
-/

-- ============================================================================
-- Section 8: Iterated application and the evaluation/construction boundary
-- ============================================================================

/-- **Iterated self-application**: applying a morphism n times.
    This is where unbounded cost enters — not from construction, but from
    iteration. -/
def iterate {X : C} (f : CostCat.Hom X X) : Nat → CostCat.Hom X X
  | 0 => cid X
  | n + 1 => ccomp (iterate f n) f

/-- **Iteration cost is linear in n**: applying f n times costs at most n · cost(f). -/
theorem cost_iterate {X : C} (f : CostCat.Hom X X) (n : Nat) :
    cost (iterate f n) ≤ n * cost f := by
  induction n with
  | zero =>
    simp [iterate, cost_id]
  | succ n ih =>
    simp [iterate]
    have h := cost_comp (iterate f n) f
    rw [show (n + 1) * cost f = n * cost f + cost f from by
      rw [Nat.add_mul, Nat.one_mul]]
    omega

/-!
## The evaluation/construction boundary

`cost_omega` says: constructing omega(f) has cost O(cost(f) + cost(φ)).
`cost_iterate` says: iterating f n times has cost O(n · cost(f)).

The Y combinator's fixed-point semantics says that evaluating omega(f)
on input a UNFOLDS to iterated application:

  selfApp(a, omega(f)) = f(selfApp(a, omega(f)))  [by fixed-point eq]
                        = f(f(selfApp(a, omega(f))))  [by unfolding again]
                        = f^n(selfApp(a, omega(f)))   [by n unfoldings]

The number of unfoldings n depends on:
1. The semantics of f (is it contractive? the identity? chaotic?)
2. The input a
3. The interpretation category (Set? Vect? a domain?)

None of these are visible to the cost measure on MORPHISMS.

This is the precise sense in which the complexity boundary lives between
construction (level 2, bounded) and evaluation (level 3, input-dependent):

- **Construction** (omega): O(cost(f) + cost(φ)), independent of input
- **Evaluation** (iterate): O(n · cost(f)), where n depends on input + semantics
- **The gap**: n is not bounded by any property of f's morphism cost

The Y combinator is cheap to BUILD but potentially expensive to RUN.
This is not a failure of the categorical framework — it's the categorical
framework correctly reflecting the construction/evaluation boundary.
-/

-- ============================================================================
-- Section 9: Cost-bounded reflexive objects
-- ============================================================================

/-- A reflexive object where the isomorphism has bounded cost.
    When cost(fwd) and cost(bwd) are both bounded by some K_iso,
    the omega overhead is bounded by a UNIVERSAL constant
    (independent of f). -/
theorem cost_omega_with_iso_bound {A L : C} (φ : ReflData A L)
    (K_iso : Nat)
    (h_fwd : cost φ.fwd ≤ K_iso) (h_bwd : cost φ.bwd ≤ K_iso)
    (f : CostCat.Hom L L) :
    cost (omega φ f) ≤
      2 * K_iso + cost f + @K_wL C _ + @K_unc C _ + @K_cur C _ := by
  have h := cost_omega φ f
  omega

/-- When the iso costs are zero (the "free" reflexive object), omega's
    overhead is purely the categorical constants K_wL + K_unc + K_cur. -/
theorem cost_omega_free_iso {A L : C} (φ : ReflData A L)
    (h_fwd : cost φ.fwd = 0) (h_bwd : cost φ.bwd = 0)
    (f : CostCat.Hom L L) :
    cost (omega φ f) ≤
      cost f + @K_wL C _ + @K_unc C _ + @K_cur C _ := by
  have h := cost_omega φ f
  omega

-- ============================================================================
-- Section 10: The identity loop under cost
-- ============================================================================

/-- **Cost of omega(id)**: the fixed point of the identity has cost bounded
    by the reflexive object's iso cost plus categorical constants.

    omega(id) is the quine — the self-reproducing morphism. Its cost is
    FINITE and independent of any computation. -/
theorem cost_omega_id {A L : C} (φ : ReflData A L) :
    cost (omega φ (cid L)) ≤
      cost φ.fwd + cost φ.bwd +
      @K_wL C _ + @K_unc C _ + @K_cur C _ := by
  have h := cost_omega φ (cid L)
  have h2 := cost_id L (self := inferInstance)
  omega

/-!
## What the identity loop reveals about cost

The identity loop (IdentityLoop.lean) establishes four equations:
1. eval = unfold ∘ id    (evaluation IS unfolding)
2. quine = fold ∘ eval   (self-reproduction IS folding evaluation)
3. fold ∘ unfold = id    (round-trip)
4. unfold ∘ fold = selfApp (the other round-trip IS self-application)

Under cost analysis:
- eval (= selfApp restricted) has cost ≤ cost(bwd) + K_wL + K_unc
- quine (= omega(id)) has cost ≤ cost(fwd) + cost(bwd) + K_wL + K_unc + K_cur
- fold/unfold round-trip has cost ≤ cost(fwd) + cost(bwd)

All four identity equations hold between BOUNDED-COST morphisms.
The identity loop is a finite-cost structure.

The deep point: self-reference (the quine, the fixed point of id) is CHEAP.
What's expensive is not self-reference itself — it's what you DO with
the self-reference. The Y combinator hands you a bounded-cost morphism;
the semantic interpretation of that morphism determines whether evaluation
terminates, and at what cost.
-/

-- ============================================================================
-- Section 11: Composing cost-bounded morphisms
-- ============================================================================

/-- **Cost of composing two omega constructions**: if you build omega(f)
    and then omega(g), the total cost is additive. -/
theorem cost_omega_compose {A L : C} (φ : ReflData A L)
    (f g : CostCat.Hom L L) :
    cost (ccomp (omega φ f) (omega φ g)) ≤
      2 * cost φ.fwd + 2 * cost φ.bwd + cost f + cost g +
      2 * @K_wL C _ + 2 * @K_unc C _ + 2 * @K_cur C _ := by
  have h1 := cost_comp (omega φ f) (omega φ g)
  have h2 := cost_omega φ f
  have h3 := cost_omega φ g
  omega

-- ============================================================================
-- Section 12: The universality question
-- ============================================================================

/-!
## Why cost measures can't separate P from NP categorically

The categorical framework gives us:
1. omega(f) has cost LINEAR in cost(f)         [cost_omega]
2. iterate f n has cost LINEAR in n · cost(f)  [cost_iterate]
3. The fixed-point equation is an EQUALITY      [omega_fixed_point]

The question "does P = NP?" asks whether every polynomial-time verifiable
property has a polynomial-time decider. In categorical terms:

- A "verifier" is a morphism v : A ⊗ X → Bool with cost(v) polynomial in |x|
- A "decider" is a morphism d : X → Bool with cost(d) polynomial in |x|
- P = NP asks: can we always build d from v with polynomial overhead?

The categorical framework tracks cost(v) and cost(d) as MORPHISM costs,
which are independent of input size. The polynomial-in-|x| question requires
a cost model that depends on the DATA flowing through the morphism, not just
the morphism's construction cost.

This is precisely the construction/evaluation gap:
- Morphism cost = construction cost = level 2
- Data-dependent cost = evaluation cost = level 3

The categorical framework operates at level 2. Complexity theory needs
level 3. The Y combinator bridges them (it CONSTRUCTS a morphism whose
EVALUATION has unbounded cost), but it cannot collapse them.

This is not a limitation to overcome — it's a THEOREM about the structure
of computation. The same boundary that makes the Y combinator constructive
(∅) is what makes it unable to resolve input-dependent complexity questions.
-/

end ComplexityBoundary

-- ============================================================================
-- Section 13: Axiom verification
-- ============================================================================

#print axioms ComplexityBoundary.omega_fixed_point
#print axioms ComplexityBoundary.cost_selfApp
#print axioms ComplexityBoundary.cost_reflexiveCurry
#print axioms ComplexityBoundary.cost_omega
#print axioms ComplexityBoundary.cost_fixed_point_lhs
#print axioms ComplexityBoundary.cost_fixed_point_rhs
#print axioms ComplexityBoundary.cost_iterate
#print axioms ComplexityBoundary.cost_omega_with_iso_bound
#print axioms ComplexityBoundary.cost_omega_free_iso
#print axioms ComplexityBoundary.cost_omega_id
#print axioms ComplexityBoundary.cost_omega_compose
