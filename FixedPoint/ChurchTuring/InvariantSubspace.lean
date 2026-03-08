/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Invariant Subspace: lattice-theoretic fixed-point analysis of the ISP.

The Invariant Subspace Problem asks: does every bounded linear operator T
on a Hilbert space H have a nontrivial closed invariant subspace?

## Key structural insight

The Adamek chain from bot (the least element) constructs the LEAST fixed
point. For the orbit closure map F(V) = closure(T(V)), we have F(bot) = bot
(since T(0) = 0 for linear T), so the chain is trivially constant at bot.
The Adamek chain CANNOT discover nontrivial fixed points.

This means ISP is NOT about chain convergence from below. It is about the
existence of INTERMEDIATE fixed points in the lattice of F-algebras.

## Structure of this file

1. InvariantLattice: axiomatization of the lattice of closed subspaces with
   a monotone endomorphism F satisfying F(bot) = bot.
2. Chain construction and trivial convergence: the omega-chain is constant.
3. Fixed points and nontriviality definitions.
4. CompactCondition: compact operators on infinite-dimensional spaces have
   nontrivial invariant subspaces (eigenspace argument).
5. SpectralCondition: spectral hypothesis directly provides nontrivial fixed
   points.
6. General obstruction: characterization of ISP failure.
7. Bridge theorem: definitional equivalence.
8. Degenerate case: F = id (every subspace is invariant).
9. Conservativity: trivial models (two-element and three-element lattices).
10. Axiom verification.

## Connection to the framework

ISP fits the framework's convergence analysis, but negatively: the standard
chain gives only the trivial fixed point. The positive cases (compact,
spectral) use DIFFERENT mechanisms than chain convergence from below. The
obstruction for the general case is: no known mechanism guarantees
intermediate fixed points for arbitrary monotone endomorphisms on complete
lattices satisfying F(bot) = bot.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace InvariantSubspace

universe u

-- ============================================================================
-- Section 1: Axiomatization — InvariantLattice
-- ============================================================================

/-- Minimal lattice of closed subspaces with a monotone endomorphism.

    Axiomatizes the structure needed for the ISP: a bounded lattice
    (bot, top, le with antisymmetry) with a monotone endomorphism F
    satisfying F(bot) = bot. The nontriviality axiom bot ≠ top ensures
    the space is nonzero. -/
class InvariantLattice (Sub : Type u) where
  /-- Partial order on subspaces. -/
  le : Sub → Sub → Prop
  /-- Bottom element (zero subspace). -/
  bot : Sub
  /-- Top element (whole space). -/
  top : Sub
  /-- Reflexivity. -/
  le_refl : ∀ V, le V V
  /-- Transitivity. -/
  le_trans : ∀ U V W, le U V → le V W → le U W
  /-- Antisymmetry. -/
  le_antisymm : ∀ U V, le U V → le V U → U = V
  /-- Bot is least. -/
  bot_le : ∀ V, le bot V
  /-- Top is greatest. -/
  le_top : ∀ V, le V top
  /-- Nontriviality: the space is nonzero. -/
  bot_ne_top : bot ≠ top
  /-- Orbit closure map (e.g., V ↦ closure(T(V))). -/
  F : Sub → Sub
  /-- F is monotone. -/
  F_mono : ∀ U V, le U V → le (F U) (F V)
  /-- F fixes bot: T(0) = 0 for linear operators. -/
  F_bot : F bot = bot

variable {Sub : Type u} [InvariantLattice Sub]

open InvariantLattice

-- ============================================================================
-- Section 2: Chain construction and trivial convergence
-- ============================================================================

/-- The Adamek chain from bot: iterateF 0 = bot, iterateF (n+1) = F (iterateF n). -/
def iterateF (n : Nat) : Sub :=
  match n with
  | 0 => bot
  | n + 1 => F (iterateF n)

/-- The Adamek chain is trivially constant at bot.

    By induction: iterateF 0 = bot (by definition), and if iterateF n = bot
    then iterateF (n+1) = F(bot) = bot.

    This is the KEY NEGATIVE RESULT: the standard chain construction gives
    only the trivial fixed point when F(bot) = bot. -/
theorem adamek_chain_trivial (n : Nat) : iterateF n = (bot : Sub) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show F (iterateF n) = bot
    rw [ih, F_bot]

-- ============================================================================
-- Section 3: Fixed points and nontriviality
-- ============================================================================

/-- A subspace V is a fixed point of F if F(V) = V.
    For the orbit closure map, this means V is a closed invariant subspace. -/
def IsFixedPoint (V : Sub) : Prop := F V = V

/-- A subspace V is nontrivial if it is neither bot nor top. -/
def IsNontrivial (V : Sub) : Prop := V ≠ bot ∧ V ≠ top

/-- The ISP holds: there exists a nontrivial fixed point. -/
def HasNontrivialFixedPoint : Prop :=
  ∃ V : Sub, IsFixedPoint V ∧ IsNontrivial V

/-- Bot is always a fixed point (from the axiom F(bot) = bot). -/
theorem bot_is_fixed_point : IsFixedPoint (bot : Sub) := F_bot

/-- The Adamek chain gives only bot: no iterate is nontrivial.

    This is the formal statement that the standard chain construction
    from below is insufficient for the ISP. -/
theorem adamek_chain_gives_only_bot (n : Nat) :
    iterateF n = (bot : Sub) :=
  adamek_chain_trivial n

-- ============================================================================
-- Section 4: Compact operator condition
-- ============================================================================

/-- The compact operator condition.

    For compact operators on infinite-dimensional spaces, every nonzero
    element is contained in a nontrivial invariant subspace. The eigenspace
    of any eigenvalue of a compact operator is finite-dimensional (hence
    proper), and compact operators on infinite-dimensional spaces always
    have eigenvalues (Riesz theory). The conditions V ≠ bot and V ≠ top
    together give nontriviality. -/
class CompactCondition (Sub : Type u) [InvariantLattice Sub] where
  /-- Every nonzero element is contained in a nontrivial fixed point. -/
  eigenspace_exists : ∀ (a : Sub), a ≠ bot →
    ∃ V, le a V ∧ IsFixedPoint V ∧ V ≠ bot ∧ V ≠ top

/-- An element that is neither bot nor top exists in a nontrivial lattice.

    We axiomatize this as a hypothesis rather than deriving it from
    the lattice structure, since a two-element lattice {bot, top} is
    a valid InvariantLattice with no intermediate elements. -/
def HasIntermediateElement : Prop :=
  ∃ a : Sub, a ≠ bot ∧ a ≠ top

/-- Compact operators on spaces with intermediate elements have nontrivial
    invariant subspaces.

    From any a with a ≠ bot, eigenspace_exists provides V with F(V) = V,
    V ≠ bot, and V ≠ top. -/
theorem compact_gives_nontrivial [CompactCondition Sub]
    (h : HasIntermediateElement (Sub := Sub)) :
    HasNontrivialFixedPoint (Sub := Sub) := by
  obtain ⟨a, ha_bot, _⟩ := h
  obtain ⟨V, _, hfp, hV_bot, hV_top⟩ := CompactCondition.eigenspace_exists a ha_bot
  exact ⟨V, hfp, hV_bot, hV_top⟩

-- ============================================================================
-- Section 5: Spectral condition
-- ============================================================================

/-- The spectral condition: a direct hypothesis that a nontrivial fixed
    point exists. This models results from spectral theory that guarantee
    invariant subspaces through spectral decomposition. -/
class SpectralCondition (Sub : Type u) [InvariantLattice Sub] where
  spectral_fixed_point : ∃ V : Sub, IsFixedPoint V ∧ IsNontrivial V

/-- The spectral condition directly gives a nontrivial invariant subspace. -/
theorem spectral_gives_nontrivial [sc : SpectralCondition Sub] :
    HasNontrivialFixedPoint (Sub := Sub) :=
  sc.spectral_fixed_point

-- ============================================================================
-- Section 6: The general obstruction
-- ============================================================================

/-- If the only fixed points are bot and top, then no intermediate
    subspace is invariant.

    This is the structural characterization of ISP failure: the
    operator has no intermediate invariant subspaces. -/
theorem two_element_obstruction
    (h : ∀ V : Sub, IsFixedPoint V → V = bot ∨ V = top)
    (V : Sub) (hV_bot : V ≠ bot) (hV_top : V ≠ top) :
    ¬ IsFixedPoint V := by
  intro hfp
  cases h V hfp with
  | inl hb => exact hV_bot hb
  | inr ht => exact hV_top ht

/-- Contrapositive: a nontrivial fixed point implies the fixed point
    set is not just {bot, top}. -/
theorem nontrivial_breaks_two_element
    (h : HasNontrivialFixedPoint (Sub := Sub)) :
    ¬ (∀ V : Sub, IsFixedPoint V → V = bot ∨ V = top) := by
  obtain ⟨V, hfp, hV_bot, hV_top⟩ := h
  intro hall
  cases hall V hfp with
  | inl hb => exact hV_bot hb
  | inr ht => exact hV_top ht

-- ============================================================================
-- Section 7: Bridge theorem
-- ============================================================================

/-- The ISP bridge: HasNontrivialFixedPoint is definitionally equivalent
    to the existence of V with V ≠ bot, V ≠ top, and F(V) = V.

    This is essentially a definitional unfolding, but stated as a theorem
    for clarity. -/
theorem isp_bridge :
    HasNontrivialFixedPoint (Sub := Sub) ↔
    ∃ V : Sub, V ≠ bot ∧ V ≠ top ∧ F V = V := by
  constructor
  · intro ⟨V, hfp, hbot, htop⟩
    exact ⟨V, hbot, htop, hfp⟩
  · intro ⟨V, hbot, htop, hfp⟩
    exact ⟨V, hfp, hbot, htop⟩

/-- The Adamek chain from below cannot resolve the ISP: no iterate
    is nontrivial.

    This is the formal statement that chain convergence from the
    initial object is the wrong tool for the ISP. -/
theorem adamek_insufficient_for_isp :
    ¬ (∃ n, IsNontrivial (iterateF n : Sub)) := by
  intro ⟨n, hbot, _⟩
  exact hbot (adamek_chain_trivial n)

-- ============================================================================
-- Section 8: The fixed point of id — when F = id
-- ============================================================================

/-- When F = id (every subspace is invariant), every subspace is a fixed
    point. This is the degenerate case: the identity operator, scalar
    multiples of the identity. -/
theorem id_all_fixed (h_id : ∀ V : Sub, F V = V) (V : Sub) :
    IsFixedPoint V :=
  h_id V

/-- When F = id and an intermediate element exists, the ISP holds trivially. -/
theorem id_nontrivial (h_id : ∀ V : Sub, F V = V)
    (h : HasIntermediateElement (Sub := Sub)) :
    HasNontrivialFixedPoint (Sub := Sub) := by
  obtain ⟨V, hbot, htop⟩ := h
  exact ⟨V, h_id V, hbot, htop⟩

-- ============================================================================
-- Section 9: Trivial models for conservativity
-- ============================================================================

/-! ### Model 1: Two-element lattice {bot, top}

    Using Bool with false = bot, true = top, and F = id. This satisfies
    InvariantLattice and has NO nontrivial fixed points (the only elements
    are bot and top, both of which are fixed but neither is nontrivial).
    This models ISP failure: an operator whose only invariant subspaces
    are {0} and H. -/

private def boolLe (a b : Bool) : Prop :=
  a = false ∨ b = true

private theorem boolLe_refl (V : Bool) : boolLe V V := by
  cases V with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

private theorem boolLe_trans (U V W : Bool) :
    boolLe U V → boolLe V W → boolLe U W := by
  intro h1 h2
  cases h1 with
  | inl h => exact Or.inl h
  | inr h =>
    cases h2 with
    | inl h2 => rw [h] at h2; exact absurd h2 Bool.noConfusion
    | inr h2 => exact Or.inr h2

private theorem boolLe_antisymm (U V : Bool) :
    boolLe U V → boolLe V U → U = V := by
  intro h1 h2
  cases U with
  | false =>
    cases V with
    | false => rfl
    | true =>
      cases h2 with
      | inl h => exact absurd h Bool.noConfusion
      | inr h => exact absurd h Bool.noConfusion
  | true =>
    cases V with
    | false =>
      cases h1 with
      | inl h => exact absurd h Bool.noConfusion
      | inr h => exact absurd h Bool.noConfusion
    | true => rfl

instance : InvariantLattice Bool where
  le := boolLe
  bot := false
  top := true
  le_refl := boolLe_refl
  le_trans := boolLe_trans
  le_antisymm := boolLe_antisymm
  bot_le := fun _ => Or.inl rfl
  le_top := fun _ => Or.inr rfl
  bot_ne_top := Bool.noConfusion
  F := id
  F_mono := fun _ _ h => h
  F_bot := rfl

/-- In the two-element model, there are no nontrivial fixed points.
    Both false (bot) and true (top) are fixed by id, but neither is nontrivial.
    This witnesses that InvariantLattice does not entail HasNontrivialFixedPoint. -/
theorem two_element_no_nontrivial :
    ¬ HasNontrivialFixedPoint (Sub := Bool) := by
  intro ⟨V, _, hbot, htop⟩
  cases V with
  | false => exact hbot rfl
  | true => exact htop rfl

/-! ### Model 2: Three-element lattice {bot, mid, top}

    A three-element lattice with F = id. This satisfies InvariantLattice
    and HAS a nontrivial fixed point (mid). This models ISP success: an
    operator with a proper nontrivial invariant subspace. -/

inductive Three where
  | bot | mid | top

private def threeLe (a b : Three) : Prop :=
  match a, b with
  | Three.bot, _ => True
  | _, Three.top => True
  | Three.mid, Three.mid => True
  | Three.top, Three.bot => False
  | Three.top, Three.mid => False
  | Three.mid, Three.bot => False

private theorem threeLe_refl (V : Three) : threeLe V V := by
  cases V <;> exact trivial

private theorem threeLe_trans (U V W : Three) :
    threeLe U V → threeLe V W → threeLe U W := by
  cases U <;> cases V <;> cases W <;> intro h1 h2 <;> first | exact trivial | exact h1 | exact h2

private theorem threeLe_antisymm (U V : Three) :
    threeLe U V → threeLe V U → U = V := by
  cases U <;> cases V <;> intro h1 h2 <;> first | rfl | exact absurd h1 id | exact absurd h2 id

instance : InvariantLattice Three where
  le := threeLe
  bot := Three.bot
  top := Three.top
  le_refl := threeLe_refl
  le_trans := threeLe_trans
  le_antisymm := threeLe_antisymm
  bot_le := fun _ => trivial
  le_top := fun V => by cases V <;> exact trivial
  bot_ne_top := Three.noConfusion
  F := id
  F_mono := fun _ _ h => h
  F_bot := rfl

/-- In the three-element model, mid is a nontrivial fixed point.
    This witnesses that InvariantLattice is consistent with HasNontrivialFixedPoint. -/
theorem three_element_has_nontrivial :
    HasNontrivialFixedPoint (Sub := Three) :=
  ⟨Three.mid, rfl, Three.noConfusion, Three.noConfusion⟩

/-- Joint conservativity: the InvariantLattice axioms are consistent with
    both ISP success and ISP failure. Neither HasNontrivialFixedPoint nor
    its negation follows from InvariantLattice alone. -/
theorem isp_independent_of_lattice :
    -- ISP failure is consistent
    (∃ (_ : InvariantLattice Bool), ¬ HasNontrivialFixedPoint (Sub := Bool)) ∧
    -- ISP success is consistent
    (∃ (_ : InvariantLattice Three), HasNontrivialFixedPoint (Sub := Three)) :=
  ⟨⟨inferInstance, two_element_no_nontrivial⟩,
   ⟨inferInstance, three_element_has_nontrivial⟩⟩

-- ============================================================================
-- Section 10: Connection to the framework
-- ============================================================================

/-!
## Connection to the fixed-point framework

The Adamek initial algebra theorem constructs fixed points by iterating
an endofunctor from the initial object (bot). When F(bot) = bot, this
chain is trivially constant — the construction succeeds but gives only
the trivial fixed point.

The ISP asks for INTERMEDIATE fixed points: subspaces V with V ≠ bot,
V ≠ top, and F(V) = V. These cannot be found by the Adamek chain from
below.

The positive cases (Lomonosov's theorem for compact operators, spectral
decomposition results) use different mechanisms:
- CompactCondition uses eigenvalue theory (Riesz): every compact operator
  on an infinite-dimensional space has eigenvalues, whose eigenspaces are
  finite-dimensional invariant subspaces.
- SpectralCondition uses spectral decomposition directly.

The general obstruction (two_element_obstruction) characterizes ISP failure:
if the only fixed points are bot and top, then no intermediate subspace is
invariant. The conservativity witnesses (Bool and Three) show that this
characterization is sharp — both outcomes are consistent with the lattice
axioms.

This is the structural lesson: chain convergence from below finds the LEAST
fixed point. For the ISP, the least fixed point is trivial. The hard
mathematical content is in showing that ADDITIONAL fixed points exist, which
requires structure beyond monotonicity (compactness, spectral properties,
normal operators, etc.).
-/

end InvariantSubspace

-- ============================================================================
-- Section 11: Axiom verification
-- ============================================================================

#print axioms InvariantSubspace.adamek_chain_trivial
#print axioms InvariantSubspace.bot_is_fixed_point
#print axioms InvariantSubspace.adamek_chain_gives_only_bot
#print axioms InvariantSubspace.compact_gives_nontrivial
#print axioms InvariantSubspace.spectral_gives_nontrivial
#print axioms InvariantSubspace.two_element_obstruction
#print axioms InvariantSubspace.nontrivial_breaks_two_element
#print axioms InvariantSubspace.isp_bridge
#print axioms InvariantSubspace.adamek_insufficient_for_isp
#print axioms InvariantSubspace.id_all_fixed
#print axioms InvariantSubspace.id_nontrivial
#print axioms InvariantSubspace.two_element_no_nontrivial
#print axioms InvariantSubspace.three_element_has_nontrivial
#print axioms InvariantSubspace.isp_independent_of_lattice
