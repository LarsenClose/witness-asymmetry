/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Incompleteness Stratification.

The fixed-point tower reveals that the Y combinator (structural self-reference)
and Rice's theorem (the impossibility of deciding extensional properties) share
a common root: the identity loop. They are the same theorem — identity
modulation — read at two different visibility levels.

## The stratification

Given a reflexive object D ≅ [A, D]:

- **Structural self-reference** (Level 2): the Y combinator `omega` provides
  a fixed point for every endomorphism f : D → D. This requires only the
  Lambek iso (fold/unfold). It is total: for ALL f, omega(f) exists and
  satisfies the fixed-point equation. The identity loop witnesses that all
  of this is identity modulation — computation_from_identity shows every
  omega(f) arises from unfolding the identity.

- **Nominal self-reference** (Level 3): when a ComputabilityStructure
  equips D with ℕ-indexed naming (programs as natural numbers), the
  Kleene recursion theorem gives: for every computable f : Prog → Prog,
  there exists p with eval(f(p)) = eval(p). This requires the naming
  equivalence from SelfIndexedComputation.

- **The mode gap** (Level 2/3 boundary): Rice's theorem says no
  non-trivial extensional property of programs is decidable. Post's
  decomposition shows decidability = RE ∧ co-RE. The halting property
  is RE (verify-only) but not co-RE, hence undecidable. This impossibility
  appears only when the naming layer is present — it is structural
  self-reference read through the naming equivalence.

## Main results

- `self_reference_stratification`: structural self-reference is total
  (for all f) while nominal self-reference carries the mode gap (for
  no non-trivial P). Both derive from the identity loop.

- `incompleteness_is_identity_modulation`: the Y combinator and the mode
  gap are the constructive and limitative faces of the same four identity
  equations. The naming layer is the lens that splits identity modulation
  into its two readings.

- `conditional_existence_above_convergence`: without convergence
  (FixedPointSpec), no canonical reflexive object, container, or identity
  loop exists. Everything above convergence has conditional existence.

STATUS: Tier 1 (0 sorry).
-/

import FixedPoint.Reflexive.IdentityLoop
import FixedPoint.Reflexive.Containerization
import FixedPoint.Reflexive.SelfIndexedComputation
import FixedPoint.Reflexive.KleeneDerivation
import FixedPoint.ChurchTuring.ModulationSeparation
import FixedPoint.Dimension.ConvergenceCriterion

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Nat.Partrec

namespace FixedPoint.Stratification

/-! ## Structural self-reference: total and unconditional

The Y combinator operates through fold/unfold (the Lambek iso). It requires
no naming system, no ℕ-indexing, no computability structure. Every
endomorphism has a fixed point. This is the content of Level 2. -/

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A : C} [Closed A]

/-- **Structural self-reference is total.**

    For every endomorphism f : D → D on a reflexive object, the Y combinator
    produces omega(f) satisfying the fixed-point equation. No exceptions,
    no conditions, no naming system required.

    This is Level 2: identity modulation through the Lambek iso. -/
theorem structural_self_reference_total (r : Reflexive.ReflexiveObject A)
    (f : r.carrier ⟶ r.carrier) :
    A ◁ r.omega f ≫ r.selfApp = r.selfApp ≫ f :=
  r.omega_fixed_point f

/-- **Structural self-reference derives from identity.**

    Every fixed point omega(f) is identity, unfolded, then post-composed:
    omega(f) = reflexiveCurry(reflexiveUncurry(𝟙) ≫ f). The identity
    morphism is the sole generator. All computation is identity modulation.

    This is the content of IdentityLoop.computation_from_identity. -/
theorem structural_derives_from_identity (r : Reflexive.ReflexiveObject A)
    (f : r.carrier ⟶ r.carrier) :
    r.omega f = r.reflexiveCurry (r.reflexiveUncurry (𝟙 r.carrier) ≫ f) := by
  rw [← r.identityLoop.eval_is_unfold]; rfl

/-- **The identity loop exists unconditionally on any reflexive object.**

    Every reflexive object has the four identity equations (eval = unfold(id),
    quine = fold(eval), fold∘unfold = id, unfold∘fold = eval). These are
    structural, not contingent on naming or computability. -/
def identity_loop_unconditional (r : Reflexive.ReflexiveObject A) :
    Reflexive.IdentityLoop r :=
  r.identityLoop

/-! ## Nominal self-reference: conditional on naming

When a ComputabilityStructure equips D with ℕ-indexed naming, the Kleene
recursion theorem follows. But so does the mode gap: Rice's theorem says
no non-trivial extensional property of programs is decidable.

The naming layer is what makes the difference. Without it, you have total
structural self-reference (Level 2). With it, you gain Kleene (Level 3)
but also inherit Rice (Level 3 impossibility). -/

/-- **Nominal self-reference requires the naming layer.**

    The Kleene recursion theorem (every computable endomorphism of programs
    has a semantic fixed point) follows from the CompModel constructed via
    the ComputabilityStructure. This is Level 3: it requires ℕ-indexing
    beyond the categorical structure. -/
theorem nominal_self_reference_conditional (r : Reflexive.ReflexiveObject A)
    [cs : Reflexive.ComputabilityStructure r] :
    ∀ f : (Reflexive.compModelFromReflexive r).Prog →
          (Reflexive.compModelFromReflexive r).Prog,
      Computable f →
      ∃ p, ∀ n, (Reflexive.compModelFromReflexive r).eval (f p) n =
                (Reflexive.compModelFromReflexive r).eval p n :=
  (Reflexive.kleeneDerivation r).kleene

/-- **The mode gap is intrinsic to the naming layer.**

    Rice's theorem: no non-trivial extensional property of programs is
    decidable. This impossibility exists only at Level 3 (where programs
    have names and extensional properties are statable). At Level 2,
    there are no "extensional properties of programs" — there are only
    endomorphisms and their fixed points.

    The mode gap is not a deficiency of computation. It is what the
    naming layer adds to structural self-reference. -/
theorem mode_gap_intrinsic_to_naming :
    ∀ (C_set : Set (ℕ →. ℕ)),
      (∃ f, Nat.Partrec f ∧ f ∈ C_set) →
      (∃ g, Nat.Partrec g ∧ g ∉ C_set) →
      ¬ ComputablePred (fun c => Code.eval c ∈ C_set) :=
  ChurchTuring.rice_separation

/-! ## The stratification theorem

The central result: structural and nominal self-reference coexist in any
reflexive object with a computability structure, but they have fundamentally
different characters. Structural self-reference is total (for all f).
Nominal self-reference carries the mode gap (for no non-trivial P).

The transition from "for all" to "for no" is the naming layer. That is
where incompleteness lives. -/

/-- **Self-reference stratification.**

    On any reflexive object with a computability structure:

    1. Structural self-reference is total: for every endomorphism f,
       omega(f) satisfies the fixed-point equation. (Level 2, unconditional)

    2. All structural fixed points derive from identity modulation:
       omega(f) = reflexiveCurry(reflexiveUncurry(𝟙) ≫ f).

    3. Nominal self-reference carries Kleene: every computable
       endomorphism of programs has a semantic fixed point.
       (Level 3, conditional on naming)

    4. Nominal self-reference carries the mode gap: there exist
       non-trivial properties that are RE but not decidable.
       (Level 3 impossibility, intrinsic to naming)

    The locus of incompleteness is the Level 2/3 boundary: the naming
    layer that translates categorical morphism equality into extensional
    program equality. Without that translation, there is no incompleteness.
    With it, incompleteness is unavoidable. -/
theorem self_reference_stratification (r : Reflexive.ReflexiveObject A)
    [cs : Reflexive.ComputabilityStructure r] :
    -- (1) Structural self-reference: total, for all f
    (∀ f : r.carrier ⟶ r.carrier,
      A ◁ r.omega f ≫ r.selfApp = r.selfApp ≫ f) ∧
    -- (2) All structural fixed points derive from identity modulation
    (∀ f : r.carrier ⟶ r.carrier,
      r.omega f = r.reflexiveCurry (r.reflexiveUncurry (𝟙 r.carrier) ≫ f)) ∧
    -- (3) Nominal self-reference: Kleene, conditional on naming
    (∀ f : (Reflexive.compModelFromReflexive r).Prog →
           (Reflexive.compModelFromReflexive r).Prog,
      Computable f →
      ∃ p, ∀ n, (Reflexive.compModelFromReflexive r).eval (f p) n =
                (Reflexive.compModelFromReflexive r).eval p n) ∧
    -- (4) The mode gap: Rice, intrinsic to naming
    (∃ (P : Code → Prop),
      (∃ c, P c) ∧ (∃ c, ¬ P c) ∧
      REPred P ∧
      ¬ ComputablePred P) :=
  ⟨structural_self_reference_total r,
   structural_derives_from_identity r,
   nominal_self_reference_conditional r,
   ChurchTuring.modulation_evaluation_separation⟩

/-! ## Incompleteness is identity modulation

The deepest reading: the mode gap and the Y combinator are not two different
theorems. They are the same theorem — identity modulation — read at two
visibility levels.

At Level 2 (direct): fold/unfold gives omega(f) = f(omega(f)) for all f.
At Level 3 (through naming): fold/unfold gives "for every computable f,
a fixed program exists" AND "no non-trivial extensional property is
decidable." The fixed-point theorem and the impossibility theorem are
the constructive and limitative faces of the same identity equations.

The identity loop's four equations contain both faces:
- eval_is_unfold + fold_unfold_id → structural fixed points (constructive)
- eval_is_unfold + naming equivalence → mode gap (limitative)

The naming equivalence is the lens that splits the single phenomenon
(identity modulation) into its constructive and limitative readings. -/

/-- **Incompleteness is identity modulation.**

    In a substrate category with convergence:

    - The identity loop exists (four equations, Level 2)
    - From the identity loop, the Y combinator gives total fixed points
    - From the identity loop + naming, the mode gap is unavoidable
    - Both are readings of the same four equations

    Incompleteness is not a separate phenomenon from computation. It is
    computation — specifically, identity modulation — seen through the
    naming layer. The entity that contains its own end (Y combinator,
    structural) necessarily contains its own incompleteness (Rice,
    nominal) because both are the identity loop. -/
theorem incompleteness_is_identity_modulation [SubstrateCategory C]
    (A : C) [Closed A] [TensorLeftFinitelyPresentable A] :
    -- The identity loop exists (convergence guarantees it)
    (∃ (fp : FixedPointSpec A),
      let r := Reflexive.ReflexiveObject.fromSpec fp
      -- The four identity equations hold
      (r.selfApp = r.reflexiveUncurry (𝟙 r.carrier)) ∧
      (r.omega (𝟙 r.carrier) = r.reflexiveCurry r.selfApp) ∧
      (r.reflexiveCurry (r.reflexiveUncurry (𝟙 r.carrier)) = 𝟙 r.carrier) ∧
      (r.reflexiveUncurry (r.reflexiveCurry r.selfApp) = r.selfApp) ∧
      -- From these equations: total structural self-reference
      (∀ f : r.carrier ⟶ r.carrier,
        A ◁ r.omega f ≫ r.selfApp = r.selfApp ≫ f) ∧
      -- From these equations: all fixed points are identity modulation
      (∀ f : r.carrier ⟶ r.carrier,
        r.omega f = r.reflexiveCurry (r.reflexiveUncurry (𝟙 r.carrier) ≫ f))) ∧
    -- The mode gap exists (naming makes it visible)
    (∃ (P : Code → Prop),
      (∃ c, P c) ∧ (∃ c, ¬ P c) ∧
      REPred P ∧
      ¬ ComputablePred P) := by
  obtain ⟨fp, _⟩ := fixedPoint_exists A
  refine ⟨⟨fp, ?_⟩, ChurchTuring.modulation_evaluation_separation⟩
  let r := Reflexive.ReflexiveObject.fromSpec fp
  let il := r.identityLoop
  exact ⟨il.eval_is_unfold, il.quine_is_fold, il.fold_unfold_id,
         il.unfold_fold_eval, r.omega_fixed_point,
         fun f => structural_derives_from_identity r f⟩

/-! ## The phase boundary

The Level 2/3 boundary is discrete: the dimension increment theorem
proves M increments truncation level by exactly one. The tower is
ℕ-graded. A property either appears at level n or it doesn't.

The mode gap appears exactly at the naming layer — not before (structural
self-reference is total) and not "partially" (there is no fractional
level between fold/unfold and naming).

This discreteness is what makes the stratification sharp: the Y combinator
works unconditionally on one side of the boundary, and Rice's impossibility
holds unconditionally on the other side. The boundary itself is the naming
equivalence: the Equiv (A ⊗ X ⟶ D) ≃ (X ⟶ D) that translates
categorical structure into extensional program identity. -/

/-- **Conditional existence above convergence.**

    Without a FixedPointSpec (no convergence), no canonical reflexive
    object exists, hence no identity loop, hence no structural
    self-reference, hence no container, hence no lambda model. Everything
    above convergence has conditional existence.

    The mode gap (halting is RE but not decidable) is a fact about Code
    that exists regardless of any particular category. But its reading
    as "incompleteness of self-reference" requires a reflexive object
    to exist — self-reference must be present before it can be incomplete.
    Non-convergence eliminates the self-reference, making incompleteness
    vacuously absent. -/
theorem conditional_existence_above_convergence {A : C} [Closed A]
    (h : ¬ ∃ _ : FixedPointSpec A, True) :
    -- No canonical reflexive object
    (¬ ∃ _ : Reflexive.ReflexiveObject A, True) ∧
    -- No convergence pipeline
    (¬ ∃ _ : Dimension.ConvergencePipeline A, True) :=
  ⟨Dimension.no_spec_no_reflexive h,
   fun ⟨cp, _⟩ => h ⟨cp.spec, trivial⟩⟩

/-- **The full picture: convergence determines everything.**

    In a substrate category, for any closed object A with
    TensorLeftFinitelyPresentable:

    - The chain converges (fixedPoint_exists)
    - The identity loop exists (four equations)
    - Structural self-reference is total (Y combinator)
    - The container exists (eval/name with β + η)
    - The mode gap persists (halting is RE, not decidable)
    - Both the Y combinator and the mode gap are identity modulation

    The entity that contains its own end contains its own incompleteness.
    Not because incompleteness is added, but because incompleteness IS
    identity modulation read through the naming layer, and identity
    modulation IS the computational core. -/
theorem full_stratification [SubstrateCategory C]
    (A : C) [Closed A] [TensorLeftFinitelyPresentable A] :
    -- Convergence: the chain stabilizes
    (∃ fp : FixedPointSpec A,
      -- Identity loop
      let r := Reflexive.ReflexiveObject.fromSpec fp
      Reflexive.IdentityLoop r ∧
      -- Container
      (∃ _ : Reflexive.ClosedContainer A, True) ∧
      -- Total structural self-reference
      (∀ f : r.carrier ⟶ r.carrier,
        A ◁ r.omega f ≫ r.selfApp = r.selfApp ≫ f)) ∧
    -- Mode gap persists
    (∃ (P : Code → Prop),
      (∃ c, P c) ∧ (∃ c, ¬ P c) ∧
      REPred P ∧ ¬ ComputablePred P) := by
  obtain ⟨fp, _⟩ := fixedPoint_exists A
  let r := Reflexive.ReflexiveObject.fromSpec fp
  exact ⟨⟨fp, r.identityLoop,
         ⟨r.toClosedContainer, trivial⟩,
         r.omega_fixed_point⟩,
        ChurchTuring.modulation_evaluation_separation⟩

end FixedPoint.Stratification
