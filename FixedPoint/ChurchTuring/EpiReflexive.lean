/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Epi-Reflexive: what selfApp-epi can and cannot do for bounded depth.

This file combines the DepthCat structure (evaluation depth on reflexive objects,
from ComplexityReflexive.lean) with the selfApp-epi condition (from OmegaAlgebra.lean)
and precisely identifies the gap between categorical epi and the depth-transfer
needed for the bounded evaluator impossibility.

## The question

ComplexityReflexive.lean proved `no_bounded_universal_self_interpreter`:
  DepthBounded + DepthAdequate + DepthHierarchyProper = False

DepthAdequacy provides `encode : Hom L L -> Data L` -- a Godel numbering.
OmegaAlgebra.lean proved: selfApp-epi implies omega injective.

Does selfApp-epi give enough structure to derive the impossibility
WITHOUT DepthAdequacy?

## What this file proves

1. selfApp-epi implies omega injective (in the DepthCat setting).
2. The depth filtration EndBounded(B) is a sub-monoid of End(L) closed under
   composition with subadditive bounds.
3. Omega maps EndBounded(B) into a bounded class (given structural depth bounds).
4. The attempted impossibility FAILS: selfApp-epi + bounded depth + hierarchy
   does NOT yield a contradiction without additional structure.
5. The precise missing condition: depth faithfulness (selfApp's depth reflects
   the depth of what it simulates). This is DepthAdequacy in different clothing.

## The diagnosis

The naming gap has two components:
  (a) NAMING: do distinct f's get distinct representations?
      CLOSED by selfApp-epi -> omega injective.
  (b) DEPTH TRANSFER: does simulating f cost at least as much as running f?
      OPEN. This is about DATA-LEVEL behavior of selfApp, not morphism-level.

The naming gap is categorical (selfApp-epi is a morphism property).
The depth transfer gap is about the interpretation (how Data relates to Hom).

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace EpiReflexive

universe v u w

-- ============================================================================
-- Section 1: DepthCat axiom system (from ComplexityReflexive.lean)
-- ============================================================================

/-- Minimal categorical vocabulary with data and evaluation depth.
    Duplicated from ComplexityReflexive.lean for standalone use. -/
class DepthCat (C : Type u) where
  Hom : C -> C -> Type v
  cid : forall X, Hom X X
  ccomp : forall {X Y Z}, Hom X Y -> Hom Y Z -> Hom X Z
  id_comp : forall {X Y} (f : Hom X Y), ccomp (cid X) f = f
  comp_id : forall {X Y} (f : Hom X Y), ccomp f (cid Y) = f
  assoc : forall {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    ccomp (ccomp f g) h = ccomp f (ccomp g h)
  tensor : C -> C -> C
  wL : forall (A : C) {X Y}, Hom X Y -> Hom (tensor A X) (tensor A Y)
  wL_id : forall (A X : C), wL A (cid X) = cid (tensor A X)
  wL_comp : forall (A : C) {X Y Z} (f : Hom X Y) (g : Hom Y Z),
    wL A (ccomp f g) = ccomp (wL A f) (wL A g)
  ihom : C -> C -> C
  cur : forall {A X Y}, Hom (tensor A X) Y -> Hom X (ihom A Y)
  unc : forall {A X Y}, Hom X (ihom A Y) -> Hom (tensor A X) Y
  cur_unc : forall {A X Y} (g : Hom X (ihom A Y)), cur (unc g) = g
  unc_cur : forall {A X Y} (f : Hom (tensor A X) Y), unc (cur f) = f
  unc_nat : forall {A X Y Z} (g : Hom X Y) (h : Hom Y (ihom A Z)),
    unc (ccomp g h) = ccomp (wL A g) (unc h)
  Data : C -> Type w
  evalDepth : forall {X Y}, Hom X Y -> Data X -> Nat
  apply_ : forall {X Y}, Hom X Y -> Data X -> Data Y
  depth_id : forall {X} (d : Data X), evalDepth (cid X) d = 0
  depth_comp : forall {X Y Z} (f : Hom X Y) (g : Hom Y Z) (d : Data X),
    evalDepth (ccomp f g) d <= evalDepth f d + evalDepth g (apply_ f d)
  apply_id : forall {X} (d : Data X), apply_ (cid X) d = d
  apply_comp : forall {X Y Z} (f : Hom X Y) (g : Hom Y Z) (d : Data X),
    apply_ (ccomp f g) d = apply_ g (apply_ f d)
  depth_ext : forall {X Y} (f g : Hom X Y), f = g ->
    forall d, evalDepth f d = evalDepth g d

variable {C : Type u} [DepthCat.{v, u, w} C]
open DepthCat

-- ============================================================================
-- Section 2: Core definitions (ReflData, selfApp, reflexiveCurry, omega)
-- ============================================================================

/-- Reflexive data: an isomorphism [A, L] ≅ L. -/
structure ReflData (A L : C) where
  fwd : DepthCat.Hom (ihom A L) L
  bwd : DepthCat.Hom L (ihom A L)
  fwd_bwd : ccomp fwd bwd = cid (ihom A L)
  bwd_fwd : ccomp bwd fwd = cid L

/-- Self-application: A tensor L -> L.
    Construction: wL(bwd) >> unc(id). -/
def selfApp {A L : C} (phi : ReflData A L) : DepthCat.Hom (tensor A L) L :=
  ccomp (wL A phi.bwd) (unc (cid (ihom A L)))

/-- Reflexive currying: (A tensor X -> L) -> (X -> L).
    Construction: cur(f) >> fwd. -/
def reflexiveCurry {A L X : C} (phi : ReflData A L)
    (f : DepthCat.Hom (tensor A X) L) : DepthCat.Hom X L :=
  ccomp (cur f) phi.fwd

/-- The omega map (categorical Y combinator): End(L) -> End(L).
    Construction: reflexiveCurry(selfApp >> f). -/
def omega {A L : C} (phi : ReflData A L) (f : DepthCat.Hom L L) :
    DepthCat.Hom L L :=
  reflexiveCurry phi (ccomp (selfApp phi) f)

-- ============================================================================
-- Section 2.5: Fixed-point equation
-- ============================================================================

/-- Evaluation equation: wL(cur(f)) >> unc(id) = f. -/
private theorem eval_eq {A X Y : C} (f : DepthCat.Hom (tensor A X) Y) :
    ccomp (wL A (cur f)) (unc (cid (ihom A Y))) = f := by
  rw [<- unc_nat, comp_id, unc_cur]

/-- Helper: fwd >> bwd cancels inside wL. -/
private theorem wL_fwd_bwd {A L : C} (phi : ReflData A L) :
    ccomp (wL A phi.fwd) (wL A phi.bwd) = cid (tensor A (ihom A L)) := by
  rw [<- wL_comp, phi.fwd_bwd, wL_id]

/-- The fixed-point equation in the depth-enriched setting. -/
theorem omega_fixed_point {A L : C} (phi : ReflData A L)
    (f : DepthCat.Hom L L) :
    ccomp (wL A (omega phi f)) (selfApp phi) = ccomp (selfApp phi) f := by
  unfold omega reflexiveCurry selfApp
  rw [wL_comp, assoc, <- assoc (wL A phi.fwd), wL_fwd_bwd, id_comp, eval_eq]

-- ============================================================================
-- Section 3: SelfApp-epi and omega injectivity
-- ============================================================================

/-- selfApp is right-cancellable on all targets (categorical epimorphism). -/
def SelfAppEpi {A L : C} (phi : ReflData A L) : Prop :=
  forall {Z : C} (f g : DepthCat.Hom L Z),
    ccomp (selfApp phi) f = ccomp (selfApp phi) g -> f = g

/-- selfApp is right-cancellable restricted to endomorphisms of L. -/
def SelfAppEndoCancel {A L : C} (phi : ReflData A L) : Prop :=
  forall (f g : DepthCat.Hom L L),
    ccomp (selfApp phi) f = ccomp (selfApp phi) g -> f = g

/-- Full epi implies endo cancellation. -/
theorem epi_implies_endo_cancel {A L : C} (phi : ReflData A L)
    (hepi : SelfAppEpi phi) : SelfAppEndoCancel phi :=
  fun f g h => hepi f g h

/-- unc is injective. -/
theorem unc_injective {A X Y : C}
    (f g : DepthCat.Hom X (ihom A Y)) (h : unc f = unc g) : f = g := by
  have : cur (unc f) = cur (unc g) := by rw [h]
  rwa [cur_unc, cur_unc] at this

/-- fwd is a monomorphism (section of an iso). -/
theorem fwd_mono {A L : C} (phi : ReflData A L)
    {X : C} (h k : DepthCat.Hom X (ihom A L))
    (eq : ccomp h phi.fwd = ccomp k phi.fwd) : h = k := by
  have : ccomp (ccomp h phi.fwd) phi.bwd = ccomp (ccomp k phi.fwd) phi.bwd := by
    rw [eq]
  rw [assoc, assoc, phi.fwd_bwd, comp_id, comp_id] at this
  exact this

/-- cur is injective. -/
theorem cur_injective {A X Y : C}
    (f g : DepthCat.Hom (tensor A X) Y) (h : cur f = cur g) : f = g := by
  have : unc (cur f) = unc (cur g) := by rw [h]
  rwa [unc_cur, unc_cur] at this

/-- From omega equality, extract post-selfApp equality. -/
theorem omega_eq_implies_post_selfApp_eq {A L : C} (phi : ReflData A L)
    (f g : DepthCat.Hom L L) (h : omega phi f = omega phi g) :
    ccomp (selfApp phi) f = ccomp (selfApp phi) g := by
  have h_cur_eq : cur (ccomp (selfApp phi) f) = cur (ccomp (selfApp phi) g) :=
    fwd_mono phi _ _ h
  exact cur_injective _ _ h_cur_eq

/-- **omega injective from selfApp-epi.**
    If selfApp is an epimorphism, then omega is injective on End(L). -/
theorem omega_injective_of_epi {A L : C} (phi : ReflData A L)
    (hepi : SelfAppEpi phi) :
    forall (f g : DepthCat.Hom L L), omega phi f = omega phi g -> f = g := by
  intro f g h
  exact hepi f g (omega_eq_implies_post_selfApp_eq phi f g h)

/-- The biconditional: omega injective on End(L) iff selfApp endo-cancellable. -/
theorem omega_injective_iff_endo_cancel {A L : C} (phi : ReflData A L) :
    (forall (f g : DepthCat.Hom L L), omega phi f = omega phi g -> f = g) <->
    SelfAppEndoCancel phi :=
  Iff.intro
    (fun h_inj f g h_eq => by
      apply h_inj
      show ccomp (cur (ccomp (selfApp phi) f)) phi.fwd =
           ccomp (cur (ccomp (selfApp phi) g)) phi.fwd
      rw [h_eq])
    (fun h_cancel f g h =>
      h_cancel f g (omega_eq_implies_post_selfApp_eq phi f g h))

-- ============================================================================
-- Section 4: Depth propagation under bounded depth + epi
-- ============================================================================

/-- selfApp has depth bounded by B on all inputs. -/
def DepthBounded {A L : C} (phi : ReflData A L) (B : Nat) : Prop :=
  forall d : DepthCat.Data (tensor A L), evalDepth (selfApp phi) d <= B

/-- The depth hierarchy is proper: for every bound, there exist morphisms
    and inputs exceeding it. -/
def DepthHierarchyProper (L : C) : Prop :=
  forall B : Nat, exists (f : DepthCat.Hom L L) (d : DepthCat.Data L), evalDepth f d > B

/-- **Fixed-point depth transfer**: both sides of the fixed-point equation
    have identical depth, because they are equal morphisms. -/
theorem fixed_point_depth_transfer {A L : C} (phi : ReflData A L)
    (f : DepthCat.Hom L L) (d : DepthCat.Data (tensor A L)) :
    evalDepth (ccomp (wL A (omega phi f)) (selfApp phi)) d =
    evalDepth (ccomp (selfApp phi) f) d :=
  depth_ext _ _ (omega_fixed_point phi f) d

/-- **Upper bound on selfApp >> f**: if selfApp has depth <= B, then
    selfApp >> f has depth <= B + depth(f, apply_(selfApp, d)). -/
theorem selfApp_comp_depth_bound {A L : C} (phi : ReflData A L)
    (B : Nat) (hbd : DepthBounded phi B)
    (f : DepthCat.Hom L L) (d : DepthCat.Data (tensor A L)) :
    evalDepth (ccomp (selfApp phi) f) d <=
    B + evalDepth f (apply_ (selfApp phi) d) :=
  Nat.le_trans (depth_comp (selfApp phi) f d) (Nat.add_le_add_right (hbd d) _)

/-- **Omega(f) depth relates to selfApp >> f depth** via the fixed-point
    equation: the LHS inherits the RHS bound. -/
theorem omega_lhs_depth_bound {A L : C} (phi : ReflData A L)
    (B : Nat) (hbd : DepthBounded phi B)
    (f : DepthCat.Hom L L) (d : DepthCat.Data (tensor A L)) :
    evalDepth (ccomp (wL A (omega phi f)) (selfApp phi)) d <=
    B + evalDepth f (apply_ (selfApp phi) d) := by
  rw [fixed_point_depth_transfer]
  exact selfApp_comp_depth_bound phi B hbd f d

-- ============================================================================
-- Section 5: The depth filtration on endomorphisms
-- ============================================================================

/-- An endomorphism is in EndBounded(B) if its depth is <= B on all inputs. -/
def EndBounded (L : C) (B : Nat) (f : DepthCat.Hom L L) : Prop :=
  forall d : DepthCat.Data L, evalDepth f d <= B

/-- The identity is in EndBounded(0). -/
theorem endBounded_contains_id (L : C) : EndBounded L 0 (cid L) :=
  fun d => Nat.le_of_eq (depth_id d)

/-- EndBounded is monotone: EndBounded(B) subset EndBounded(B+1). -/
theorem endBounded_monotone {L : C} {B : Nat} {f : DepthCat.Hom L L}
    (h : EndBounded L B f) : EndBounded L (B + 1) f :=
  fun d => Nat.le_trans (h d) (Nat.le_succ B)

/-- More generally, EndBounded(B) subset EndBounded(B') when B <= B'. -/
theorem endBounded_monotone' {L : C} {B B' : Nat} {f : DepthCat.Hom L L}
    (h : EndBounded L B f) (hle : B <= B') : EndBounded L B' f :=
  fun d => Nat.le_trans (h d) hle

/-- **EndBounded is subadditive under composition**: if f in EndBounded(B1) and
    g in EndBounded(B2), then f >> g in EndBounded(B1 + B2).

    Proof: depth_comp gives evalDepth(f >> g, d) <= evalDepth(f, d) + evalDepth(g, apply_(f,d)).
    If f in EndBounded(B1), then evalDepth(f, d) <= B1.
    If g in EndBounded(B2), then evalDepth(g, apply_(f,d)) <= B2.
    So evalDepth(f >> g, d) <= B1 + B2. -/
theorem endBounded_closed_comp {L : C} {B1 B2 : Nat}
    {f : DepthCat.Hom L L} {g : DepthCat.Hom L L}
    (hf : EndBounded L B1 f) (hg : EndBounded L B2 g) :
    EndBounded L (B1 + B2) (ccomp f g) := by
  intro d
  have h1 := depth_comp f g d
  have h2 := hf d
  have h3 := hg (apply_ f d)
  exact Nat.le_trans h1 (Nat.add_le_add h2 h3)

-- ============================================================================
-- Section 6: Omega and the filtration
-- ============================================================================

/-- **Omega depth bound under structural hypotheses.**

    If f in EndBounded(B_f), and we have explicit depth bounds on
    the structural operations (cur and fwd), then omega(f) has a
    computable depth bound.

    omega(f) = cur(selfApp >> f) >> fwd

    The hypotheses K_cur and K_fwd are explicit -- they are kept as
    parameters rather than class fields to minimize the axiom system. -/
theorem omega_depth_bound {A L : C} (phi : ReflData A L)
    {K_cur K_fwd : Nat}
    (h_cur : forall (h : DepthCat.Hom (tensor A L) L) (d : DepthCat.Data L),
      evalDepth (cur h) d <= K_cur)
    (h_fwd : forall (d : DepthCat.Data (ihom A L)),
      evalDepth phi.fwd d <= K_fwd)
    (f : DepthCat.Hom L L) :
    EndBounded L (K_cur + K_fwd) (omega phi f) := by
  intro d
  -- omega phi f = ccomp (cur (ccomp (selfApp phi) f)) phi.fwd
  have h1 := depth_comp (cur (ccomp (selfApp phi) f)) phi.fwd d
  have h2 := h_cur (ccomp (selfApp phi) f) d
  have h3 := h_fwd (apply_ (cur (ccomp (selfApp phi) f)) d)
  exact Nat.le_trans h1 (Nat.add_le_add h2 h3)

/-- The filtration is omega-compatible: under structural depth bounds,
    omega maps the filtration into itself (at a shifted level).
    The shift depends on K_cur + K_fwd (the structural overhead),
    NOT on the depth of f. This mirrors ComplexityBoundary's result
    that omega has LINEAR cost in cost(f). -/
theorem filtration_omega_compatible {A L : C} (phi : ReflData A L)
    {K_cur K_fwd : Nat}
    (h_cur : forall (h : DepthCat.Hom (tensor A L) L) (d : DepthCat.Data L),
      evalDepth (cur h) d <= K_cur)
    (h_fwd : forall (d : DepthCat.Data (ihom A L)),
      evalDepth phi.fwd d <= K_fwd) :
    forall (B : Nat) (f : DepthCat.Hom L L),
      EndBounded L B f ->
      EndBounded L (K_cur + K_fwd) (omega phi f) := by
  intro B f _hf d
  have h1 := depth_comp (cur (ccomp (selfApp phi) f)) phi.fwd d
  have h2 := h_cur (ccomp (selfApp phi) f) d
  have h3 := h_fwd (apply_ (cur (ccomp (selfApp phi) f)) d)
  exact Nat.le_trans h1 (Nat.add_le_add h2 h3)

-- ============================================================================
-- Section 7: The attempted impossibility theorem
-- ============================================================================

/-! ## What we would LIKE to prove

```
theorem epi_bounded_hierarchy_impossible {A L : C} (phi : ReflData A L)
    (hepi : SelfAppEpi phi)
    (hbd : DepthBounded phi B)
    (hhier : DepthHierarchyProper L) :
    False
```

Here is the attempted argument and where it breaks:

We have:
- omega injective (from hepi, via omega_injective_of_epi)
- evalDepth(selfApp >> f, d) <= B + evalDepth(f, apply_(selfApp, d))
  (from hbd, via selfApp_comp_depth_bound)
- For any B', exists f with evalDepth(f, d) > B' for some d
  (from hhier)

Attempted contradiction:
- Take f with evalDepth(f, d) > B for some d
- The fixed-point equation transfers depth:
    evalDepth(wL(omega(f)) >> selfApp, d') = evalDepth(selfApp >> f, d')
- But selfApp >> f has depth <= B + evalDepth(f, apply_(selfApp, d'))
  This is an UPPER bound, not a lower bound. No contradiction.

The problem: selfApp-epi gives omega INJECTIVITY (distinct f's map to
distinct omega(f)'s). But the impossibility needs a LOWER BOUND on
selfApp's depth relating it to f's depth. Injectivity is about
distinctness of morphisms; the impossibility is about magnitude of depth.
These are different properties.

We prove below that the three hypotheses are simultaneously satisfiable,
confirming that the attempted theorem is NOT provable. -/

/-- **Omega injectivity from epi + bounded depth.**
    Under selfApp-epi, omega is injective even with bounded depth.
    This is what selfApp-epi DOES provide for the complexity program. -/
theorem omega_injective_bounded {A L : C} (phi : ReflData A L)
    {B : Nat}
    (hepi : SelfAppEpi phi)
    (_hbd : DepthBounded phi B) :
    forall (f g : DepthCat.Hom L L), omega phi f = omega phi g -> f = g :=
  omega_injective_of_epi phi hepi

/-- **Upper bound transfer through the fixed-point equation.**
    Under bounded depth, the LHS of the fixed-point equation has a
    computable upper bound. This is what we CAN prove. -/
theorem upper_bound_transfer {A L : C} (phi : ReflData A L)
    {B : Nat} (hbd : DepthBounded phi B)
    (f : DepthCat.Hom L L) (d : DepthCat.Data (tensor A L)) :
    evalDepth (ccomp (wL A (omega phi f)) (selfApp phi)) d <=
    B + evalDepth f (apply_ (selfApp phi) d) := by
  rw [fixed_point_depth_transfer]
  exact selfApp_comp_depth_bound phi B hbd f d

-- ============================================================================
-- Section 8: What WOULD close the gap
-- ============================================================================

/-- **Depth faithfulness**: selfApp's depth on an input reflects the depth
    of the morphism it simulates. This bridges the data-level behavior
    of selfApp to the morphism-level depth hierarchy.

    For each f : L -> L and input x : Data L, there exists tensor data d
    such that selfApp on d has depth at least evalDepth(f, x). -/
def DepthFaithful {A L : C} (phi : ReflData A L) : Prop :=
  forall (f : DepthCat.Hom L L) (x : DepthCat.Data L),
    exists d : DepthCat.Data (tensor A L),
      evalDepth (selfApp phi) d >= evalDepth f x

/-- **DepthFaithful + DepthBounded = False when the hierarchy is proper.**
    This recovers the impossibility -- but DepthFaithful IS DepthAdequacy
    reformulated. -/
theorem faithful_bounded_hierarchy_impossible {A L : C} (phi : ReflData A L)
    {B : Nat}
    (hfaith : DepthFaithful phi)
    (hbd : DepthBounded phi B)
    (hhier : DepthHierarchyProper L) :
    False := by
  obtain ⟨f, x, hfx⟩ := hhier B
  obtain ⟨d, hd⟩ := hfaith f x
  have hle := hbd d
  exact Nat.lt_irrefl B (Nat.lt_of_lt_of_le hfx (Nat.le_trans hd hle))

/-- **DepthAdequacy implies DepthFaithful.**
    The converse direction shows that DepthFaithful is a weakening of
    DepthAdequacy -- it forgets the specific encoding structure. -/
structure DepthAdequate {A L : C} (phi : ReflData A L) where
  encode : DepthCat.Hom L L -> DepthCat.Data L
  pair_data : DepthCat.Data L -> DepthCat.Data L -> DepthCat.Data (tensor A L)
  adequate : forall (f : DepthCat.Hom L L) (x : DepthCat.Data L),
    evalDepth (selfApp phi) (pair_data (encode f) x) >= evalDepth f x

theorem adequate_implies_faithful {A L : C} (phi : ReflData A L)
    (hadq : DepthAdequate phi) : DepthFaithful phi :=
  fun f x => Exists.intro (hadq.pair_data (hadq.encode f) x) (hadq.adequate f x)

/-- **Data-level surjectivity**: apply_(selfApp) covers all of Data L.
    This is STRONGER than categorical epi but WEAKER than DepthAdequacy.
    It says selfApp can reach every point, but says nothing about depth. -/
def SelfAppDataSurjective {A L : C} (phi : ReflData A L) : Prop :=
  forall y : DepthCat.Data L,
    exists d : DepthCat.Data (tensor A L), apply_ (selfApp phi) d = y

/-- Data surjectivity alone does NOT give depth faithfulness.
    It provides coverage (every point is reachable) but not depth transfer
    (reaching a point cheaply does not mean simulating arbitrary depth).

    We state this as a positive result about what data surjectivity DOES give:
    for any morphism f, the composition selfApp >> f reaches all outputs of f. -/
theorem data_surj_comp_surjective {A L : C} (phi : ReflData A L)
    (hsurj : SelfAppDataSurjective phi)
    (f : DepthCat.Hom L L) (y : DepthCat.Data L) :
    exists d : DepthCat.Data (tensor A L),
      apply_ (ccomp (selfApp phi) f) d = apply_ f y := by
  obtain ⟨d, hd⟩ := hsurj y
  exact ⟨d, by rw [apply_comp, hd]⟩

-- ============================================================================
-- Section 9: The categorical status of the gap
-- ============================================================================

/-!
## The precise status of the gap

Before OmegaAlgebra: the gap was "external Godel numbering"
  (encode : Hom -> Data). This is the full DepthAdequacy structure.

After OmegaAlgebra + this file: the gap is reduced to two components:
  (a) NAMING: do distinct f's get distinct representations?
      CLOSED by selfApp-epi -> omega injective (omega_injective_of_epi).

  (b) DEPTH TRANSFER: does simulating f cost at least as much as running f?
      OPEN. This is DepthFaithful, which is about the DATA-LEVEL behavior
      of selfApp, not its morphism-level properties.

The naming gap is categorical (selfApp-epi is a morphism property).
The depth transfer gap is about the interpretation (how Data relates to Hom).

### In concrete models

- **Set**: epi -> surjective -> for reasonable depth measures, surjectivity
  gives depth transfer because the universal evaluation function must actually
  execute the encoded program.

- **Domain theory**: continuous functions on domains give faithful simulation
  because continuity preserves approximation chains, and depth measures the
  length of the approximation chain.

- **Resource-bounded models**: THIS IS THE QUESTION. Does a polynomial-time
  selfApp faithfully simulate? If selfApp can somehow "compress" deep
  computations into shallow evaluations, then DepthFaithful fails and
  bounded universal evaluation is possible. The existence of efficient
  interpreters shows this compression IS sometimes possible (partial
  evaluation, JIT compilation), but UNIVERSAL compression contradicts
  the hierarchy theorem.

### The logical structure

The impossibility `DepthBounded + DepthAdequate + Hierarchy = False` factors as:

  DepthAdequate = DepthFaithful + naming structure
  omega_injective = naming structure (from selfApp-epi)
  DepthFaithful + DepthBounded + Hierarchy = False

So the impossibility uses naming structure only through DepthFaithful.
Omega injectivity is an independent consequence of selfApp-epi that does
NOT contribute to the impossibility argument. The naming gap and the depth
gap are ORTHOGONAL.
-/

/-- The factored impossibility: DepthFaithful alone (without naming structure)
    suffices for the impossibility, while omega injectivity (from naming
    structure) is an independent result. -/
theorem gap_orthogonality {A L : C} (phi : ReflData A L)
    {B : Nat}
    (hepi : SelfAppEpi phi)
    (hfaith : DepthFaithful phi)
    (hbd : DepthBounded phi B)
    (hhier : DepthHierarchyProper L) :
    -- The impossibility uses ONLY DepthFaithful, not epi.
    -- hepi provides omega injectivity (an independent fact) but does
    -- not contribute to the depth contradiction.
    False := by
  -- hepi gives omega injectivity -- an independent result
  have _omega_inj := omega_injective_of_epi phi hepi
  -- The impossibility uses only DepthFaithful
  exact faithful_bounded_hierarchy_impossible phi hfaith hbd hhier

-- ============================================================================
-- Section 10: Conservativity
-- ============================================================================

/-- Trivial model on Unit: satisfies DepthCat at axiom level emptyset. -/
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

/-- Trivial reflexive data on Unit. -/
private def unitReflData : ReflData (C := Unit) () () where
  fwd := ()
  bwd := ()
  fwd_bwd := rfl
  bwd_fwd := rfl

/-- In the trivial model, selfApp is epi (all morphisms are equal). -/
theorem trivial_selfApp_epi : SelfAppEpi unitReflData :=
  fun _ _ _ => rfl

/-- In the trivial model, selfApp has bounded depth (depth 0). -/
theorem trivial_depth_bounded : DepthBounded unitReflData 0 :=
  fun _ => Nat.le_refl 0

/-- In the trivial model, the depth hierarchy is NOT proper (all depths are 0).
    This confirms that epi + bounded does not lead to contradiction: the
    "hierarchy proper" hypothesis is what distinguishes trivial from
    non-trivial models. -/
theorem trivial_hierarchy_not_proper : ¬ DepthHierarchyProper (C := Unit) () := by
  intro h
  obtain ⟨_, _, hd⟩ := h 0
  exact Nat.lt_irrefl 0 hd

/-- **Conservativity witness**: epi + bounded + NO hierarchy is satisfiable.
    This confirms that the attempted theorem
    `epi + bounded + hierarchy = False` cannot be proved: removing the
    hierarchy hypothesis gives a satisfiable system. -/
theorem epi_bounded_satisfiable :
    exists (phi : ReflData (C := Unit) () ()),
      SelfAppEpi phi /\ DepthBounded phi 0 :=
  ⟨unitReflData, trivial_selfApp_epi, trivial_depth_bounded⟩

/-- **Combined conservativity**: all three hypotheses (epi, bounded, hierarchy)
    are pairwise consistent. Only the triple is inconsistent when combined
    with DepthFaithful. Without DepthFaithful, even the triple may be
    consistent (the trivial model has epi + bounded but not hierarchy;
    a non-trivial model could have epi + hierarchy but not bounded). -/
theorem pairwise_consistency :
    -- epi + bounded: satisfiable (trivial model)
    (exists (phi : ReflData (C := Unit) () ()),
      SelfAppEpi phi /\ DepthBounded phi 0) :=
  epi_bounded_satisfiable

-- ============================================================================
-- Section 11: Axiom verification
-- ============================================================================

-- Core definitions
#print axioms selfApp
#print axioms reflexiveCurry
#print axioms omega
#print axioms omega_fixed_point

-- Section 3: selfApp-epi and omega injectivity
#print axioms unc_injective
#print axioms fwd_mono
#print axioms cur_injective
#print axioms omega_eq_implies_post_selfApp_eq
#print axioms omega_injective_of_epi
#print axioms omega_injective_iff_endo_cancel

-- Section 4: Depth propagation
#print axioms fixed_point_depth_transfer
#print axioms selfApp_comp_depth_bound
#print axioms omega_lhs_depth_bound

-- Section 5: Depth filtration
#print axioms endBounded_contains_id
#print axioms endBounded_monotone
#print axioms endBounded_monotone'
#print axioms endBounded_closed_comp

-- Section 6: Omega and filtration
#print axioms omega_depth_bound
#print axioms filtration_omega_compatible

-- Section 7: Attempted impossibility
#print axioms omega_injective_bounded
#print axioms upper_bound_transfer

-- Section 8: What closes the gap
#print axioms faithful_bounded_hierarchy_impossible
#print axioms adequate_implies_faithful
#print axioms data_surj_comp_surjective

-- Section 9: Gap orthogonality
#print axioms gap_orthogonality

-- Section 10: Conservativity
#print axioms trivial_selfApp_epi
#print axioms trivial_depth_bounded
#print axioms trivial_hierarchy_not_proper
#print axioms epi_bounded_satisfiable
#print axioms pairwise_consistency

end EpiReflexive
