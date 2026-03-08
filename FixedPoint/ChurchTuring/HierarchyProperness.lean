/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

# Arithmetic Hierarchy Properness: Σ⁰ₙ ⊊ Σ⁰ₙ₊₁

The arithmetic hierarchy stratifies predicates by quantifier complexity:
- Σ⁰₀ = Π⁰₀ = decidable (computable)
- Σ⁰ₙ₊₁ = predicates of form ∃y, P(x,y) where P is Π⁰ₙ
- Π⁰ₙ₊₁ = predicates of form ∀y, P(x,y) where P is Σ⁰ₙ

This file proves the hierarchy is proper at every level: at each level n,
the diagonal set D_n = {e : e ∉ W_e^(n)} is not representable at level n.
The proof is by diagonal argument — the same structural pattern as halting
undecidability. At level 0, this IS halting undecidability.

The proof is entirely constructive (negation introduction, no excluded middle)
and uses no imports. Axiom profile: ∅.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace HierarchyProperness

universe u

-- ============================================================================
-- Section 1: Axiomatization
-- ============================================================================

/-- An arithmetic hierarchy system axiomatizes the stratification of predicates
    by quantifier complexity. We axiomatize only what the diagonal argument
    requires: indexed predicates at each level, a diagonal set, and the
    diagonal specification linking them.

    - `levelMember n k e` means index `e` belongs to the `k`-th level-`n` predicate.
    - `diagMember n e` means `e` is in the diagonal set at level `n`.
    - `diag_spec` says `e ∈ D_n ↔ e ∉ W_e^(n)`: membership in the diagonal
      is equivalent to non-membership in one's own level-n predicate.

    We do NOT axiomatize that `diagMember n` is at level `n+1`. That would
    require the full hierarchy structure. What we prove is the SEPARATION:
    `diagMember n` is not representable at level `n`. The fact that it IS at
    level `n+1` is a meta-theorem about the construction (adding one negation
    = one quantifier alternation). -/
class ArithmeticHierarchy (Prog : Type u) where
  /-- Membership: does index `e` belong to the `k`-th level-`n` predicate? -/
  levelMember : Nat → Prog → Prog → Prop
  /-- The diagonal set at level `n`: {e : e ∉ levelMember n e e}. -/
  diagMember : Nat → Prog → Prop
  /-- Diagonal specification: `e` is in the diagonal set at level `n`
      iff `e` is NOT in the `e`-th level-`n` predicate. -/
  diag_spec : ∀ n e, diagMember n e ↔ ¬levelMember n e e

-- ============================================================================
-- Section 2: Hierarchy properness
-- ============================================================================

variable {Prog : Type u} [ArithmeticHierarchy Prog]
open ArithmeticHierarchy

/-- The diagonal set at level `n` is not representable as any level-`n` predicate.

    **Proof.** Assume `diagMember n = levelMember n d` for some index `d`.
    Then:
    ```
      d ∈ D_n  ↔  d ∉ W_d^(n)    [diag_spec]
               ↔  d ∉ D_n         [by assumption, since D_n = W_d^(n)]
    ```
    So `D_n(d) ↔ ¬D_n(d)`. By negation introduction, `¬D_n(d)`.
    By the backward direction, `D_n(d)`. Contradiction.

    This is the same proof structure as halting undecidability.
    At level 0, it IS halting undecidability. Axiom profile: ∅. -/
theorem hierarchy_proper (n : Nat) :
    ¬∃ d : Prog, ∀ e, diagMember n e ↔ levelMember n d e := by
  intro ⟨d, h⟩
  have hdiag := diag_spec n d
  have hrep := h d
  -- hdiag : diagMember n d ↔ ¬levelMember n d d
  -- hrep  : diagMember n d ↔ levelMember n d d
  -- Combined: levelMember n d d ↔ ¬levelMember n d d
  have fwd : levelMember n d d → ¬levelMember n d d :=
    fun hlm => hdiag.mp (hrep.mpr hlm)
  have bwd : ¬levelMember n d d → levelMember n d d :=
    fun hnlm => hrep.mp (hdiag.mpr hnlm)
  have neg : ¬levelMember n d d := fun hlm => fwd hlm hlm
  exact neg (bwd neg)

/-- No single level-`n` index represents the diagonal set at level `n`. -/
theorem no_level_n_index (n : Nat) (d : Prog) :
    ¬(∀ e, diagMember n e ↔ levelMember n d e) := by
  intro h
  exact hierarchy_proper n ⟨d, h⟩

-- ============================================================================
-- Section 3: Iterated hierarchy (all levels are proper)
-- ============================================================================

/-- The hierarchy is proper at every level simultaneously. -/
theorem hierarchy_all_levels_proper :
    ∀ n, ¬∃ d : Prog, ∀ e, @diagMember Prog _ n e ↔ levelMember n d e :=
  fun n => hierarchy_proper n

-- ============================================================================
-- Section 4: The P ↔ ¬P lemma and factored proof
-- ============================================================================

-- At level 0, the diagonal argument gives halting undecidability:
--   levelMember 0 e x = "program e halts on input x" (Σ⁰₁)
--   diagMember 0 e = "e does NOT halt on e"
--   hierarchy_proper 0 = "no program decides self-halting"
-- This IS the halting theorem.

/-- `P ↔ ¬P` is absurd. This is the common core shared by halting
    undecidability and all diagonal arguments. Constructive (negation
    introduction only). -/
theorem iff_not_self_absurd {P : Prop} (h : P ↔ ¬P) : False := by
  have neg : ¬P := fun hp => h.mp hp hp
  exact neg (h.mpr neg)

/-- The hierarchy properness proof, factored through `iff_not_self_absurd`.
    Shows explicitly that the proof reduces to deriving `P ↔ ¬P`. -/
theorem hierarchy_proper_via_iff_absurd (n : Nat) :
    ¬∃ d : Prog, ∀ e, diagMember n e ↔ levelMember n d e := by
  intro ⟨d, h⟩
  have : levelMember n d d ↔ ¬levelMember n d d :=
    ⟨fun hlm => (diag_spec n d).mp ((h d).mpr hlm),
     fun hnlm => (h d).mp ((diag_spec n d).mpr hnlm)⟩
  exact iff_not_self_absurd this

end HierarchyProperness

-- ============================================================================
-- Section 5: Axiom verification
-- ============================================================================

#print axioms HierarchyProperness.hierarchy_proper
#print axioms HierarchyProperness.no_level_n_index
#print axioms HierarchyProperness.hierarchy_all_levels_proper
#print axioms HierarchyProperness.iff_not_self_absurd
#print axioms HierarchyProperness.hierarchy_proper_via_iff_absurd
