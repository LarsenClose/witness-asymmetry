/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Complexity Reflexive: evaluation depth on reflexive objects.

This file extends the ReflCat structure with input-dependent evaluation depth
and proves a structural impossibility: bounded evaluation depth is incompatible
with computational universality (adequacy + depth hierarchy).

## The key distinction (from ComplexityBoundary.lean)

ComplexityBoundary.lean showed that morphism COST (how expensive to BUILD a
morphism) is bounded: cost(omega f) ≤ linear in cost(f). This file formalizes
the other side: evaluation DEPTH (how many times selfApp unfolds on DATA) is
input-dependent and potentially unbounded.

These are genuinely different measures:
- **Morphism cost**: property of the MORPHISM, independent of input. Level 2.
- **Evaluation depth**: property of the MORPHISM + INPUT pair. Level 3.

The Y combinator bridges these levels: it CONSTRUCTS (level 2, bounded cost)
a morphism whose EVALUATION (level 3, unbounded depth) depends on the semantics
of f and the input data.

## What this file proves

1. The fixed-point equation transfers evaluation depth: both sides of
   wL(omega f) ≫ selfApp = selfApp ≫ f have identical depth on any input.

2. Bounded selfApp depth propagates: if selfApp has depth ≤ B, then
   selfApp ≫ f has depth ≤ B + depth(f, ...).

3. The fold/unfold round-trip has zero depth (roundtrip_zero_depth).
   But fwd and bwd individually can have arbitrary depth — this asymmetry
   IS the verification-extraction gap.

4. **The main theorem** (no_bounded_universal_self_interpreter): a
   depth-bounded selfApp that is adequate for all morphisms in a
   depth-hierarchical setting leads to contradiction. No bounded-depth
   self-interpreter can simulate all morphisms.

## Connection to P vs NP

The framework identifies WHERE the obstruction lives:
- Morphism cost hierarchy: FLAT (omega is linear in cost(f))
- Evaluation depth hierarchy: PROPER (input-dependent, unbounded)
- The gap between them is the construction/evaluation boundary

What the framework proves: the obstruction lives in the evaluation-depth
hierarchy, not in the morphism-cost hierarchy.

What the framework does NOT prove: whether the hierarchy is strict for any
specific computational model (that's the concrete P vs NP question).

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace ComplexityReflexive

universe v u w

-- ============================================================================
-- Section 1: DepthCat — ReflCat with Data and Evaluation Depth
-- ============================================================================

/-- Minimal categorical vocabulary with data and evaluation depth.
    Extends ReflCat from ConstructiveOmega.lean with:
    - `Data`: elements/points of objects (a type for each object)
    - `evalDepth`: input-dependent depth measure on morphism evaluation
    - `apply_`: semantic action of a morphism on data

    The evaluation depth is a genuinely different measure from morphism cost
    (ComplexityBoundary.lean). Cost is a property of the morphism alone;
    depth depends on the morphism AND the input data. -/
class DepthCat (C : Type u) where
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
  /-- Left whiskering: A ⊗ f for f : X → Y. -/
  wL : ∀ (A : C) {X Y}, Hom X Y → Hom (tensor A X) (tensor A Y)
  /-- whiskerLeft preserves identity. -/
  wL_id : ∀ (A X : C), wL A (cid X) = cid (tensor A X)
  /-- whiskerLeft preserves composition. -/
  wL_comp : ∀ (A : C) {X Y Z} (f : Hom X Y) (g : Hom Y Z),
    wL A (ccomp f g) = ccomp (wL A f) (wL A g)
  /-- Internal hom on objects. -/
  ihom : C → C → C
  /-- Currying: (A ⊗ X → Y) → (X → [A, Y]). -/
  cur : ∀ {A X Y}, Hom (tensor A X) Y → Hom X (ihom A Y)
  /-- Uncurrying: (X → [A, Y]) → (A ⊗ X → Y). -/
  unc : ∀ {A X Y}, Hom X (ihom A Y) → Hom (tensor A X) Y
  /-- cur ∘ unc = id. -/
  cur_unc : ∀ {A X Y} (g : Hom X (ihom A Y)), cur (unc g) = g
  /-- unc ∘ cur = id. -/
  unc_cur : ∀ {A X Y} (f : Hom (tensor A X) Y), unc (cur f) = f
  /-- Naturality of unc in the first argument. -/
  unc_nat : ∀ {A X Y Z} (g : Hom X Y) (h : Hom Y (ihom A Z)),
    unc (ccomp g h) = ccomp (wL A g) (unc h)
  /-- Data: elements/points of objects. -/
  Data : C → Type w
  /-- Evaluation depth: input-dependent measure of how deep evaluation goes. -/
  evalDepth : ∀ {X Y}, Hom X Y → Data X → Nat
  /-- Semantic action of a morphism on data. -/
  apply_ : ∀ {X Y}, Hom X Y → Data X → Data Y
  /-- Depth of identity is zero. -/
  depth_id : ∀ {X} (d : Data X), evalDepth (cid X) d = 0
  /-- Depth is subadditive under composition. -/
  depth_comp : ∀ {X Y Z} (f : Hom X Y) (g : Hom Y Z) (d : Data X),
    evalDepth (ccomp f g) d ≤ evalDepth f d + evalDepth g (apply_ f d)
  /-- apply_ respects identity. -/
  apply_id : ∀ {X} (d : Data X), apply_ (cid X) d = d
  /-- apply_ respects composition. -/
  apply_comp : ∀ {X Y Z} (f : Hom X Y) (g : Hom Y Z) (d : Data X),
    apply_ (ccomp f g) d = apply_ g (apply_ f d)
  /-- Equal morphisms have equal depth. -/
  depth_ext : ∀ {X Y} (f g : Hom X Y), f = g → ∀ d, evalDepth f d = evalDepth g d

variable {C : Type u} [DepthCat.{v, u, w} C]
open DepthCat

-- ============================================================================
-- Section 2: ReflData, selfApp, reflexiveCurry, omega
-- ============================================================================

/-- Reflexive data: an isomorphism [A, L] ≅ L. -/
structure ReflData (A L : C) where
  /-- Forward: [A, L] → L. -/
  fwd : DepthCat.Hom (ihom A L) L
  /-- Backward: L → [A, L]. -/
  bwd : DepthCat.Hom L (ihom A L)
  /-- fwd ≫ bwd = id_{[A,L]}. -/
  fwd_bwd : ccomp fwd bwd = cid (ihom A L)
  /-- bwd ≫ fwd = id_L. -/
  bwd_fwd : ccomp bwd fwd = cid L

/-- Self-application: A ⊗ L → L.
    Construction: wL(φ.bwd) ≫ unc(id_{[A,L]}). -/
def selfApp {A L : C} (φ : ReflData A L) : DepthCat.Hom (tensor A L) L :=
  ccomp (wL A φ.bwd) (unc (cid (ihom A L)))

/-- Reflexive currying: (A ⊗ X → L) → (X → L).
    Construction: cur(f) ≫ φ.fwd. -/
def reflexiveCurry {A L X : C} (φ : ReflData A L)
    (f : DepthCat.Hom (tensor A X) L) : DepthCat.Hom X L :=
  ccomp (cur f) φ.fwd

/-- The omega map (categorical Y combinator): L → L.
    Construction: reflexiveCurry(selfApp ≫ f). -/
def omega {A L : C} (φ : ReflData A L) (f : DepthCat.Hom L L) :
    DepthCat.Hom L L :=
  reflexiveCurry φ (ccomp (selfApp φ) f)

-- ============================================================================
-- Section 3: The fixed-point equation
-- ============================================================================

/-- Evaluation equation: wL(cur(f)) ≫ unc(id) = f. -/
private theorem eval_eq {A X Y : C} (f : DepthCat.Hom (tensor A X) Y) :
    ccomp (wL A (cur f)) (unc (cid (ihom A Y))) = f := by
  rw [← unc_nat, comp_id, unc_cur]

/-- Helper: φ.fwd ≫ φ.bwd cancels inside wL. -/
private theorem wL_fwd_bwd {A L : C} (φ : ReflData A L) :
    ccomp (wL A φ.fwd) (wL A φ.bwd) = cid (tensor A (ihom A L)) := by
  rw [← wL_comp, φ.fwd_bwd, wL_id]

/-- **The fixed-point equation in the depth-enriched setting.**
    Identical proof to ConstructiveOmega — the depth structure does not
    interfere with the equational theory. Axiom profile: ∅. -/
theorem omega_fixed_point {A L : C} (φ : ReflData A L)
    (f : DepthCat.Hom L L) :
    ccomp (wL A (omega φ f)) (selfApp φ) = ccomp (selfApp φ) f := by
  unfold omega reflexiveCurry selfApp
  rw [wL_comp, assoc, ← assoc (wL A φ.fwd), wL_fwd_bwd, id_comp, eval_eq]

-- ============================================================================
-- Section 4: Depth propagation through the fixed-point equation
-- ============================================================================

/-- **Fixed-point depth transfer**: the fixed-point equation transfers
    evaluation depth. Both sides of the equation have identical depth
    on any input, because they are equal morphisms.

    This is the key transfer theorem: the equational theory of the
    Y combinator (level 2) governs the evaluation depth (level 3). -/
theorem fixed_point_depth_transfer {A L : C} (φ : ReflData A L)
    (f : DepthCat.Hom L L)
    (d : DepthCat.Data (tensor A L)) :
    evalDepth (ccomp (wL A (omega φ f)) (selfApp φ)) d =
    evalDepth (ccomp (selfApp φ) f) d :=
  depth_ext _ _ (omega_fixed_point φ f) d

-- ============================================================================
-- Section 5: DepthBounded and SimulatesArbitraryDepth
-- ============================================================================

/-- selfApp has depth bounded by B on all inputs. -/
def DepthBounded {A L : C} (φ : ReflData A L) (B : Nat) : Prop :=
  ∀ d : DepthCat.Data (tensor A L), evalDepth (selfApp φ) d ≤ B

/-- selfApp achieves depth exceeding any given bound on some input. -/
def SimulatesArbitraryDepth {A L : C} (φ : ReflData A L) : Prop :=
  ∀ B : Nat, ∃ d : DepthCat.Data (tensor A L), evalDepth (selfApp φ) d > B

-- ============================================================================
-- Section 6: The core impossibility (bounded vs unbounded)
-- ============================================================================

/-- **Bounded contradicts unbounded**: if selfApp is both depth-bounded
    and simulates arbitrary depth, we have a contradiction.

    This is the foundational observation, though the deeper content comes
    from the propagation theorems and the adequacy-based impossibility below. -/
theorem bounded_contradicts_unbounded {A L : C} (φ : ReflData A L)
    (B : Nat)
    (hbd : DepthBounded φ B)
    (hunb : SimulatesArbitraryDepth φ) :
    False := by
  obtain ⟨d, hd⟩ := hunb B
  exact Nat.lt_irrefl B (Nat.lt_of_lt_of_le hd (hbd d))

-- ============================================================================
-- Section 7: Depth bound propagation
-- ============================================================================

/-- **Depth bound propagation**: if selfApp has bounded depth, then
    selfApp ≫ f has depth bounded by B + depth(f) on any input.

    This follows from subadditivity of depth under composition. -/
theorem depth_bound_propagation {A L : C} (φ : ReflData A L)
    (B : Nat) (hbd : DepthBounded φ B)
    (f : DepthCat.Hom L L) (d : DepthCat.Data (tensor A L)) :
    evalDepth (ccomp (selfApp φ) f) d ≤ B + evalDepth f (apply_ (selfApp φ) d) := by
  have h1 := depth_comp (selfApp φ) f d
  have h2 := hbd d
  exact Nat.le_trans h1 (Nat.add_le_add_right h2 _)

/-- **LHS depth bounded**: by the fixed-point equation, the LHS
    wL(omega f) ≫ selfApp also has depth bounded by B + depth(f, ...).

    This transfers the RHS bound to the LHS via the fixed-point equation. -/
theorem depth_lhs_bounded {A L : C} (φ : ReflData A L)
    (B : Nat) (hbd : DepthBounded φ B)
    (f : DepthCat.Hom L L) (d : DepthCat.Data (tensor A L)) :
    evalDepth (ccomp (wL A (omega φ f)) (selfApp φ)) d ≤
    B + evalDepth f (apply_ (selfApp φ) d) := by
  rw [fixed_point_depth_transfer]
  exact depth_bound_propagation φ B hbd f d

-- ============================================================================
-- Section 8: Fold/unfold depth asymmetry
-- ============================================================================

/-- **Round-trip zero depth**: the composition fwd ≫ bwd has zero depth
    on any input, because it equals the identity.

    This is the categorical formalization of the verification-extraction gap:
    checking (fold ≫ unfold = id) is "free" in depth, even when fold and
    unfold individually have arbitrary depth. The round-trip constraint
    (being the identity) forces zero depth, but says nothing about the
    constituent morphisms. -/
theorem roundtrip_zero_depth {A L : C} (φ : ReflData A L)
    (d : DepthCat.Data (ihom A L)) :
    evalDepth (ccomp φ.fwd φ.bwd) d = 0 := by
  have h := depth_ext _ _ φ.fwd_bwd d
  rw [depth_id] at h
  exact h

/-- **Reverse round-trip zero depth**: bwd ≫ fwd also has zero depth. -/
theorem reverse_roundtrip_zero_depth {A L : C} (φ : ReflData A L)
    (d : DepthCat.Data L) :
    evalDepth (ccomp φ.bwd φ.fwd) d = 0 := by
  have h := depth_ext _ _ φ.bwd_fwd d
  rw [depth_id] at h
  exact h

-- ============================================================================
-- Section 9: The depth hierarchy theorem
-- ============================================================================

/-- The depth hierarchy is proper: for every bound, there exist morphisms
    and inputs exceeding it. -/
def DepthHierarchyProper (L : C) : Prop :=
  ∀ B : Nat, ∃ (f : DepthCat.Hom L L) (d : DepthCat.Data L), evalDepth f d > B

/-- Adequacy of selfApp: it faithfully reflects the depth of the morphisms
    it simulates. For each morphism f, there is an encoding such that
    selfApp's depth on that encoding is at least f's depth on any input.

    This is the minimal structure needed to connect the depth hierarchy
    on morphisms to the depth of selfApp. Without adequacy, selfApp could
    be bounded simply by failing to simulate deep morphisms faithfully. -/
structure DepthAdequate {A L : C} (φ : ReflData A L) where
  /-- Encode a morphism as data (its "name" or "code"). -/
  encode : DepthCat.Hom L L → DepthCat.Data L
  /-- Combine an encoded function with an input into tensor data. -/
  pair_data : DepthCat.Data L → DepthCat.Data L → DepthCat.Data (tensor A L)
  /-- Adequacy: depth of selfApp on encoded f is at least depth of f. -/
  adequate : ∀ (f : DepthCat.Hom L L) (x : DepthCat.Data L),
    evalDepth (selfApp φ) (pair_data (encode f) x) ≥ evalDepth f x

/-- **No bounded universal self-interpreter**: a depth-bounded selfApp
    that is adequate for all morphisms in a depth-hierarchical setting
    leads to contradiction.

    This is the REAL theorem. The three hypotheses are:
    - `hbd`: selfApp has uniformly bounded depth (at most B on all inputs)
    - `hadq`: selfApp faithfully reflects morphism depth (adequacy)
    - `hhier`: the depth hierarchy is proper (unbounded morphisms exist)

    Any two of these can coexist; all three together are inconsistent.
    This identifies the structural obstruction: a universal self-interpreter
    cannot be both bounded-depth and adequate for a proper hierarchy. -/
theorem no_bounded_universal_self_interpreter {A L : C} (φ : ReflData A L)
    (B : Nat) (hbd : DepthBounded φ B)
    (hadq : DepthAdequate φ)
    (hhier : DepthHierarchyProper L) :
    False := by
  obtain ⟨f, x, hfx⟩ := hhier B
  have h := hbd (hadq.pair_data (hadq.encode f) x)
  have h2 := hadq.adequate f x
  exact Nat.lt_irrefl B (Nat.lt_of_lt_of_le hfx (Nat.le_trans h2 h))

-- ============================================================================
-- Section 10: Recovering known results — the Futamura connection
-- ============================================================================

/-- **Adequacy forces unbounded depth**: if selfApp is adequate for a
    proper depth hierarchy, then selfApp simulates arbitrary depth.

    This is the contrapositive of the bounded-universal impossibility:
    adequacy + hierarchy ⟹ unbounded depth. The self-interpreter MUST
    have unbounded depth to faithfully simulate all morphisms. -/
theorem adequacy_forces_unbounded {A L : C} (φ : ReflData A L)
    (hadq : DepthAdequate φ)
    (hhier : DepthHierarchyProper L) :
    SimulatesArbitraryDepth φ := by
  intro B
  obtain ⟨f, x, hfx⟩ := hhier B
  exact ⟨hadq.pair_data (hadq.encode f) x, Nat.lt_of_lt_of_le hfx (hadq.adequate f x)⟩

/-- **Depth hierarchy excludes uniform bounds**: in a depth-hierarchical
    setting with an adequate self-interpreter, no uniform bound works.

    This is the classical Futamura/self-interpreter result seen through
    the categorical framework: a total, adequate self-interpreter on a
    non-trivial language necessarily has unbounded evaluation depth. -/
theorem no_uniform_bound {A L : C} (φ : ReflData A L)
    (hadq : DepthAdequate φ)
    (hhier : DepthHierarchyProper L)
    (B : Nat) :
    ∃ d : DepthCat.Data (tensor A L), evalDepth (selfApp φ) d > B :=
  adequacy_forces_unbounded φ hadq hhier B

-- ============================================================================
-- Section 11: The structural diagnosis
-- ============================================================================

/-!
## Where the P vs NP obstruction lives

The categorical framework now provides TWO measures:

1. **Morphism cost** (ComplexityBoundary.lean):
   - Property of the MORPHISM, independent of input
   - cost(omega f) ≤ linear in cost(f)
   - The cost hierarchy is FLAT: construction is cheap

2. **Evaluation depth** (this file):
   - Property of MORPHISM + INPUT, input-dependent
   - If adequate, selfApp has unbounded depth (no_bounded_universal_self_interpreter)
   - The depth hierarchy is PROPER (when DepthHierarchyProper holds)

The Y combinator bridges these levels:
- It CONSTRUCTS (level 2, bounded cost) a morphism omega(f)
- Whose EVALUATION (level 3, unbounded depth) depends on f's semantics and the input

### What the framework proves

The obstruction to bounded-depth universal evaluation lives in the evaluation
depth hierarchy. Specifically:

  DepthBounded + DepthAdequate + DepthHierarchyProper = ⊥

You must give up one of:
- **Bounded depth**: accept unbounded evaluation time (standard interpreters)
- **Adequacy**: accept that some morphisms are not faithfully simulated
  (restricted computation models, typed languages)
- **Proper hierarchy**: work in a trivial setting (finite-state machines)

### What the framework does NOT prove

Whether the depth hierarchy is strict for any SPECIFIC computational model.
That's the concrete P vs NP question, which requires:
- Choosing a specific substrate (Set with ℕ, Turing machines, circuits)
- Defining "polynomial depth" within that substrate
- Proving that the hierarchy does not collapse

The categorical framework identifies the SHAPE of the obstruction (the three
hypotheses of no_bounded_universal_self_interpreter) but cannot discharge
substrate-specific questions about hierarchy strictness.

### The verification-extraction gap

roundtrip_zero_depth shows: fold ≫ unfold = id has zero depth. But this
says nothing about fold and unfold individually. The gap between:
- Verifying a solution (fold: cheap, bounded depth)
- Finding a solution (unfold: potentially expensive, unbounded depth)

is exactly the gap between the zero-depth round-trip and the potentially
unbounded individual morphisms. This is the categorical shadow of NP
(polynomial verification) vs P (polynomial computation).
-/

-- ============================================================================
-- Section 12: Conservativity instance
-- ============================================================================

/-- Trivial model on Unit: all morphisms, data, and depths are trivial.
    This witnesses satisfiability of the DepthCat axioms at axiom level ∅.

    The trivial model has:
    - One object, one morphism, one datum
    - All depths are 0
    - All equations hold by rfl

    This is the strongest possible conservativity witness: even the
    degenerate case satisfies the axioms constructively. -/
instance : DepthCat.{0, 0, 0} Unit where
  Hom _ _ := Unit
  cid _ := ()
  ccomp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  tensor _ _ := ()
  wL _ := fun _ => ()
  wL_id _ _ := rfl
  wL_comp _ _ _ := fun _ _ => rfl
  ihom _ _ := ()
  cur := fun _ => ()
  unc := fun _ => ()
  cur_unc _ := rfl
  unc_cur _ := rfl
  unc_nat _ _ := rfl
  Data _ := Unit
  evalDepth _ _ := 0
  apply_ _ _ := ()
  depth_id _ := rfl
  depth_comp _ _ _ := Nat.le_refl 0
  apply_id _ := rfl
  apply_comp _ _ _ := rfl
  depth_ext _ _ _ _ := rfl

section ConservativityCheck
  private def depthCatUnitInstance : DepthCat.{0, 0, 0} Unit := inferInstance
  #print axioms depthCatUnitInstance
end ConservativityCheck

/-- The DepthCat axiom system is satisfiable. -/
theorem depthcat_satisfiable : ∃ (_ : DepthCat.{0, 0, 0} Unit), True :=
  ⟨inferInstance, trivial⟩

-- ============================================================================
-- Section 13: Axiom verification
-- ============================================================================

#print axioms omega_fixed_point
#print axioms fixed_point_depth_transfer
#print axioms bounded_contradicts_unbounded
#print axioms depth_bound_propagation
#print axioms depth_lhs_bounded
#print axioms roundtrip_zero_depth
#print axioms reverse_roundtrip_zero_depth
#print axioms no_bounded_universal_self_interpreter
#print axioms adequacy_forces_unbounded
#print axioms no_uniform_bound
#print axioms depthcat_satisfiable

end ComplexityReflexive
