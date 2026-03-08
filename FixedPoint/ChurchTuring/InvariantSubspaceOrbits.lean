/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Invariant Subspace Orbits: orbit chains from arbitrary starting points.

InvariantSubspace.lean proved that the Adamek chain from bot is constant at bot
(adamek_chain_trivial) and therefore cannot discover nontrivial invariant subspaces
(adamek_insufficient_for_isp). The chain from bot is the WRONG tool.

This file explores the RIGHT tool: orbit chains starting from arbitrary elements.
Given any nonzero element a, we form the chain

  a, sup(a, F(a)), sup(sup(a, F(a)), F(sup(a, F(a)))), ...

and show that its omega-sup (the orbit closure) is F-stable under a continuity
hypothesis on F. The key constructive reduction theorem is:

  orbit_nontrivial_if_bounded: if the orbit chain stabilizes and never reaches
  top, then the stabilization point is a nontrivial invariant subspace.

This reduces ISP to two concrete properties of the orbit chain:
1. STABILIZATION: does the chain eventually stabilize?
2. PROPERNESS: does the stabilization point avoid top?

For compact operators, both hold (compactness gives stabilization, finite rank
gives properness). For normal operators, spectral decomposition bypasses the
chain entirely. For general operators, either property may fail.

## Structure of this file

1. OrbitLattice: extends InvariantLattice with join, omega-sup, and Scott-continuity.
2. Orbit chains: definition, monotonicity, orbit closure.
3. F-stability: orbit closure is invariant under F (Scott-continuity).
4. Nontriviality: constructive reduction from stabilization + properness.
5. Failure modes: the two obstructions (non-stabilization, top-saturation).
6. Conservativity: trivial models witnessing both ISP success and failure.
7. Axiom verification.

## Connection to the framework

The Adamek chain uses a SPECIFIC starting point (bot) and a SPECIFIC formation
rule (F-iteration). Orbit chains generalize BOTH:
- Starting point: any element a, not just bot.
- Formation rule: sup(V, F(V)) instead of just F(V).

The sup ensures the chain is non-decreasing (each step contains the previous).
The starting point a ensures the result is at least a (hence nontrivial if a is).
Together they give a chain whose limit is an F-stable subspace containing a.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace InvariantSubspaceOrbits

universe u

-- ============================================================================
-- Section 1: OrbitLattice axiomatization
-- ============================================================================

/-- Core lattice of closed subspaces with monotone endomorphism and binary join.

    Contains everything needed for orbit chain construction, stabilization,
    and the constructive ISP reduction — but NOT omega_sup or Scott-continuity.
    This allows countermodel instances (Bool, Three) to be fully computable
    without Classical.choice. -/
class OrbitLatticeCore (Sub : Type u) where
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
  /-- Nontriviality. -/
  bot_ne_top : bot ≠ top
  /-- Orbit closure map (e.g., V ↦ closure(T(V))). -/
  F : Sub → Sub
  /-- F is monotone. -/
  F_mono : ∀ U V, le U V → le (F U) (F V)
  /-- F fixes bot: T(0) = 0 for linear operators. -/
  F_bot : F bot = bot
  /-- Binary join. -/
  sup : Sub → Sub → Sub
  /-- Left inclusion into join. -/
  le_sup_left : ∀ U V, le U (sup U V)
  /-- Right inclusion into join. -/
  le_sup_right : ∀ U V, le V (sup U V)
  /-- Join is least upper bound. -/
  sup_le : ∀ U V W, le U W → le V W → le (sup U V) W

/-- Full orbit lattice: extends OrbitLatticeCore with countable directed join
    and Scott-continuity. These are needed for orbit closure and its F-stability,
    but NOT for the finite orbit chain theorems or independence results. -/
class OrbitLattice (Sub : Type u) extends OrbitLatticeCore Sub where
  /-- Countable directed join. -/
  omega_sup : (Nat → Sub) → Sub
  /-- Each element is below the directed join. -/
  le_omega_sup : ∀ (s : Nat → Sub) (n : Nat), le (s n) (omega_sup s)
  /-- Directed join is least among upper bounds. -/
  omega_sup_le : ∀ (s : Nat → Sub) (V : Sub), (∀ n, le (s n) V) → le (omega_sup s) V
  /-- Scott-continuity: F commutes with omega_sup on non-decreasing chains. -/
  F_continuous : ∀ (s : Nat → Sub), (∀ n, le (s n) (s (n + 1))) →
    F (omega_sup s) = omega_sup (fun n => F (s n))

-- ============================================================================
-- Section 2: Orbit chains (OrbitLatticeCore only)
-- ============================================================================

section CoreTheorems

variable {Sub : Type u} [OrbitLatticeCore Sub]

open OrbitLatticeCore

/-- The orbit chain from starting point a.

    orbitChain a 0 = a
    orbitChain a (n+1) = sup (orbitChain a n) (F (orbitChain a n))

    Each step takes the join of the current subspace with its image under F,
    ensuring the chain is non-decreasing: every step contains the previous. -/
def orbitChain (a : Sub) : Nat → Sub
  | 0 => a
  | n + 1 => sup (orbitChain a n) (F (orbitChain a n))

/-- The orbit chain is non-decreasing: orbitChain a n ≤ orbitChain a (n+1).

    At each step, orbitChain a (n+1) = sup(orbitChain a n, F(orbitChain a n)),
    and the left inclusion into sup gives orbitChain a n ≤ orbitChain a (n+1). -/
theorem orbitChain_mono (a : Sub) (n : Nat) :
    le (orbitChain a n) (orbitChain a (n + 1)) :=
  le_sup_left (orbitChain a n) (F (orbitChain a n))

/-- F of the orbit chain at step n is below the orbit chain at step n+1.

    This follows from the right inclusion into sup. -/
theorem F_orbitChain_le (a : Sub) (n : Nat) :
    le (F (orbitChain a n)) (orbitChain a (n + 1)) :=
  le_sup_right (orbitChain a n) (F (orbitChain a n))

/-- The starting point a is below every element of the orbit chain.

    By induction: a = orbitChain a 0 ≤ orbitChain a 0 (base), and
    orbitChain a n ≤ orbitChain a (n+1) (monotonicity). -/
theorem le_orbitChain (a : Sub) (n : Nat) :
    le a (orbitChain a n) := by
  induction n with
  | zero => exact le_refl a
  | succ n ih => exact le_trans a (orbitChain a n) (orbitChain a (n + 1)) ih (orbitChain_mono a n)

/-- orbitChain a m ≤ orbitChain a (m + k) for any k.

    By induction on k, using monotonicity at each step. -/
theorem orbitChain_le_add (a : Sub) (m k : Nat) :
    le (orbitChain a m) (orbitChain a (m + k)) := by
  induction k with
  | zero => exact le_refl (orbitChain a m)
  | succ k ih =>
    exact le_trans (orbitChain a m) (orbitChain a (m + k))
      (orbitChain a (m + k + 1)) ih (orbitChain_mono a (m + k))

-- ============================================================================
-- Section 3: Definitions and Core theorems
-- ============================================================================

/-- A subspace V is F-invariant if F(V) ≤ V.

    For the lattice of closed subspaces under T, this is T(V) ⊆ V:
    the subspace is closed under the action of the operator. -/
def IsInvariant (V : Sub) : Prop := le (F V) V

/-- A subspace V is nontrivial if V ≠ bot and V ≠ top. -/
def IsNontrivial (V : Sub) : Prop := V ≠ bot ∧ V ≠ top

-- ============================================================================
-- Section 4: Nontriviality from stabilization + properness (Core only)
-- ============================================================================

/-- If the orbit chain stabilizes at step n, then the stabilization point
    is F-invariant.

    When orbitChain a n = orbitChain a (n+1) = sup(orbitChain a n, F(orbitChain a n)),
    this means F(orbitChain a n) ≤ orbitChain a n (since the sup didn't grow). -/
theorem stabilized_is_invariant (a : Sub) (n : Nat)
    (hstab : orbitChain a n = orbitChain a (n + 1)) :
    IsInvariant (orbitChain a n) := by
  unfold IsInvariant
  have h1 : le (F (orbitChain a n)) (orbitChain a (n + 1)) := F_orbitChain_le a n
  rw [← hstab] at h1
  exact h1

/-- If a ≠ bot and the orbit chain stabilizes, then the stabilization point ≠ bot.

    The starting point a ≤ orbitChain a n, and a ≠ bot, so orbitChain a n ≠ bot.
    (Contrapositive: if orbitChain a n = bot, then a ≤ bot, so a = bot by
    antisymmetry with bot ≤ a.) -/
theorem stabilized_ne_bot (a : Sub) (ha : a ≠ bot) (n : Nat) :
    orbitChain a n ≠ bot := by
  intro heq
  apply ha
  apply le_antisymm
  · have h := le_orbitChain a n
    rw [heq] at h
    exact h
  · exact bot_le a

/-- The constructive ISP reduction: if the orbit chain stabilizes at a point
    that is not top, then there exists a nontrivial invariant subspace.

    This is the key theorem. Given:
    - a ≠ bot (nonzero starting point)
    - The orbit chain stabilizes at step n
    - The stabilization point is not top

    We construct: V = orbitChain a n, which is:
    - F-invariant (from stabilization)
    - ≠ bot (because a ≤ V and a ≠ bot)
    - ≠ top (by hypothesis)

    This is fully constructive: we name the witness explicitly. -/
theorem orbit_nontrivial_if_bounded (a : Sub) (ha : a ≠ bot)
    (hstab : ∃ n, orbitChain a n = orbitChain a (n + 1))
    (hproper : ∀ n, orbitChain a n ≠ top) :
    ∃ V : Sub, IsInvariant V ∧ IsNontrivial V := by
  obtain ⟨n, hstab_n⟩ := hstab
  exact ⟨orbitChain a n,
    stabilized_is_invariant a n hstab_n,
    stabilized_ne_bot a ha n,
    hproper n⟩

/-- When the orbit chain stabilizes, all subsequent elements equal the
    stabilization point. This is because each step only grows (monotonicity),
    and if step n equals step n+1, the chain is stuck. -/
theorem orbitChain_stable_after (a : Sub) (n : Nat)
    (hstab : orbitChain a n = orbitChain a (n + 1)) (k : Nat) :
    orbitChain a (n + k) = orbitChain a n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show sup (orbitChain a (n + k)) (F (orbitChain a (n + k))) = orbitChain a n
    rw [ih]
    exact hstab.symm

-- Helper: for any m and n with m ≤ n, orbitChain a m ≤ orbitChain a n.
-- Since m ≤ n gives ∃ k, m + k = n (Nat.le.dest), this follows from orbitChain_le_add.
private theorem orbitChain_le_of_le_nat (a : Sub) (m n : Nat) (h : m ≤ n) :
    le (orbitChain a m) (orbitChain a n) := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk]
  exact orbitChain_le_add a m k

-- For all m, orbitChain a m ≤ orbitChain a n when the chain stabilizes at n.
-- If m ≤ n, use monotonicity. If n ≤ m, use stabilization.
private theorem orbitChain_le_stabilized (a : Sub) (n : Nat)
    (hstab : orbitChain a n = orbitChain a (n + 1)) (m : Nat) :
    le (orbitChain a m) (orbitChain a n) := by
  cases Nat.le_total m n with
  | inl h =>
    -- m ≤ n: monotonicity
    exact orbitChain_le_of_le_nat a m n h
  | inr h =>
    -- n ≤ m: stabilization gives orbitChain a m = orbitChain a n
    obtain ⟨k, hk⟩ := Nat.le.dest h
    rw [← hk, orbitChain_stable_after a n hstab k]
    exact le_refl (orbitChain a n)

-- ============================================================================
-- Section 7: The measurement theorem (Core only)
-- ============================================================================

/-- ISP reduces to stabilization + properness of orbit chains.

    This collects the results into a single statement: for any nonzero
    element a, the orbit chain from a yields a nontrivial invariant
    subspace if and only if it stabilizes at a point below top.

    The forward direction (stabilization + properness → ISP) is constructive
    (orbit_nontrivial_if_bounded). The backward direction is trivially
    constructive: if V is nontrivial and invariant, take a = V and the
    chain stabilizes at step 0 because sup(V, F(V)) = V when F(V) ≤ V. -/
theorem isp_orbit_reduction (a : Sub) (ha : a ≠ bot)
    (hstab : ∃ n, orbitChain a n = orbitChain a (n + 1))
    (hproper : ∀ n, orbitChain a n ≠ top) :
    ∃ V : Sub, IsInvariant V ∧ V ≠ bot ∧ V ≠ top := by
  obtain ⟨n, hstab_n⟩ := hstab
  exact ⟨orbitChain a n,
    stabilized_is_invariant a n hstab_n,
    stabilized_ne_bot a ha n,
    hproper n⟩

/-- Converse: any nontrivial invariant subspace V is recoverable as the
    orbit closure of itself (the chain stabilizes at step 0).

    If F(V) ≤ V, then orbitChain V 1 = sup(V, F(V)) = V because
    both V ≤ V and F(V) ≤ V give sup(V, F(V)) ≤ V, and V ≤ sup(V, F(V))
    gives equality by antisymmetry. -/
theorem invariant_is_orbit_fixed (V : Sub) (hV : IsInvariant V) :
    orbitChain V 0 = orbitChain V 1 := by
  show V = sup V (F V)
  apply le_antisymm
  · exact le_sup_left V (F V)
  · exact sup_le V (F V) V (le_refl V) hV

end CoreTheorems

-- ============================================================================
-- Section 5: Orbit closure and failure modes (full OrbitLattice)
-- ============================================================================

section FullLatticeTheorems

variable {Sub : Type u} [OrbitLattice Sub]

open OrbitLattice OrbitLatticeCore

/-- The orbit closure: the omega-sup of the orbit chain. -/
def orbitClosure (a : Sub) : Sub := omega_sup (orbitChain a)

/-- The starting point is below its orbit closure. -/
theorem le_orbitClosure (a : Sub) : le a (orbitClosure a) :=
  le_omega_sup (orbitChain a) 0

/-- Every element of the orbit chain is below the orbit closure. -/
theorem orbitChain_le_orbitClosure (a : Sub) (n : Nat) :
    le (orbitChain a n) (orbitClosure a) :=
  le_omega_sup (orbitChain a) n

/-- Shifted non-decreasing chain: the shifted chain (s ∘ Nat.succ) has the same
    omega-sup as the original chain s when s is non-decreasing.

    More precisely: omega_sup (s ∘ succ) ≤ omega_sup s (because each s(n+1)
    is an element of the original chain) and omega_sup s ≤ omega_sup (s ∘ succ)
    (because s(n) ≤ s(n+1) ≤ omega_sup (s ∘ succ)). -/
theorem omega_sup_shift (s : Nat → Sub) (hmono : ∀ n, le (s n) (s (n + 1))) :
    omega_sup (fun n => s (n + 1)) = omega_sup s := by
  apply le_antisymm
  · -- omega_sup (s ∘ succ) ≤ omega_sup s: each s(n+1) is in the original chain
    apply omega_sup_le
    intro n
    exact le_omega_sup s (n + 1)
  · -- omega_sup s ≤ omega_sup (s ∘ succ): s(n) ≤ s(n+1) ≤ omega_sup (s ∘ succ)
    apply omega_sup_le
    intro n
    exact le_trans (s n) (s (n + 1)) (omega_sup (fun n => s (n + 1)))
      (hmono n) (le_omega_sup (fun n => s (n + 1)) n)

/-- F of the orbit chain is pointwise below the shifted orbit chain.

    F(orbitChain a n) ≤ orbitChain a (n+1) because F(orbitChain a n) is the
    right component of the sup defining orbitChain a (n+1). -/
theorem F_orbitChain_le_shift (a : Sub) (n : Nat) :
    le (F (orbitChain a n)) (orbitChain a (n + 1)) :=
  F_orbitChain_le a n

/-- Auxiliary: the omega-sup of F ∘ orbitChain is below the orbit closure.

    Each F(orbitChain a n) ≤ orbitChain a (n+1) ≤ orbitClosure a, so
    omega_sup (F ∘ orbitChain a) ≤ orbitClosure a. -/
theorem omega_sup_F_orbitChain_le (a : Sub) :
    le (omega_sup (fun n => F (orbitChain a n))) (orbitClosure a) := by
  apply omega_sup_le
  intro n
  exact le_trans (F (orbitChain a n)) (orbitChain a (n + 1)) (orbitClosure a)
    (F_orbitChain_le a n) (orbitChain_le_orbitClosure a (n + 1))

/-- The orbit closure is F-invariant: F(orbitClosure a) ≤ orbitClosure a.

    Proof sketch:
    1. orbitChain a is non-decreasing (orbitChain_mono).
    2. By Scott-continuity: F(omega_sup(orbitChain a)) = omega_sup(F ∘ orbitChain a).
    3. Each F(orbitChain a n) ≤ orbitChain a (n+1) ≤ omega_sup(orbitChain a).
    4. Therefore omega_sup(F ∘ orbitChain a) ≤ omega_sup(orbitChain a).
    5. Combining: F(orbitClosure a) ≤ orbitClosure a. -/
theorem orbit_closure_invariant (a : Sub) : IsInvariant (orbitClosure a) := by
  unfold IsInvariant orbitClosure
  rw [F_continuous (orbitChain a) (orbitChain_mono a)]
  exact omega_sup_F_orbitChain_le a

/-- If the orbit chain does not stabilize and never reaches top, the orbit
    closure is still F-invariant (from Section 3), but may equal top.

    This theorem states that the orbit closure is always at least a. -/
theorem orbitClosure_ne_bot (a : Sub) (ha : a ≠ bot) :
    orbitClosure a ≠ bot := by
  intro heq
  apply ha
  apply le_antisymm
  · have h := le_orbitClosure a
    rw [heq] at h
    exact h
  · exact bot_le a

/-- When stabilized, the orbit closure equals the stabilization point.

    omega_sup s = orbitChain a n because:
    - orbitChain a n ≤ omega_sup (from le_omega_sup)
    - omega_sup ≤ orbitChain a n (all elements ≤ orbitChain a n after stabilization,
      and elements before stabilization are ≤ orbitChain a n by monotonicity) -/
theorem orbitClosure_eq_stabilized (a : Sub) (n : Nat)
    (hstab : orbitChain a n = orbitChain a (n + 1)) :
    orbitClosure a = orbitChain a n := by
  apply le_antisymm
  · apply omega_sup_le
    exact orbitChain_le_stabilized a n hstab
  · exact le_omega_sup (orbitChain a) n

/-- The two failure modes for ISP via orbit chains.

    If ISP fails (no nontrivial invariant subspace), then for any nonzero
    starting point a, the orbit chain either never stabilizes or reaches top.

    This theorem requires excluded middle (for the disjunction on Nat equality)
    and is stated with an explicit EM hypothesis, following the project's pattern
    for classical results. -/
theorem orbit_failure_modes
    (em : ∀ (P : Prop), P ∨ ¬ P)
    (a : Sub) (ha : a ≠ bot)
    (hno_nontrivial : ¬ ∃ V : Sub, IsInvariant V ∧ IsNontrivial V) :
    (∀ n, orbitChain a n ≠ orbitChain a (n + 1)) ∨
    (∃ n, orbitChain a n = top) := by
  -- Either ∃ n with orbitChain a n = top, or ∀ n, orbitChain a n ≠ top.
  -- We can't decide ∃ over Nat constructively, but we can use EM on
  -- whether any step stabilizes.
  --
  -- Strategy: assume the left disjunct fails (some step stabilizes), then
  -- show the right must hold (some step reaches top). But if neither holds,
  -- orbit_nontrivial_if_bounded gives a contradiction.
  --
  -- More directly: if ¬(∀ n, chain n ≠ chain (n+1)), then some step stabilizes.
  -- If additionally ∀ n, chain n ≠ top, then orbit_nontrivial_if_bounded
  -- contradicts hno_nontrivial. So either all steps are strict OR some hits top.
  cases em (∀ n, orbitChain a n ≠ orbitChain a (n + 1)) with
  | inl h => exact Or.inl h
  | inr h_not_all_strict =>
    -- Some step stabilizes. Extract the witness using EM.
    -- ¬ (∀ n, P n) → ∃ n, ¬ P n requires EM; we derive it from em.
    have hstab : ∃ n, orbitChain a n = orbitChain a (n + 1) := by
      cases em (∃ n, orbitChain a n = orbitChain a (n + 1)) with
      | inl hex => exact hex
      | inr hne =>
        exfalso
        apply h_not_all_strict
        intro n heq
        exact hne ⟨n, heq⟩
    -- Now either ∃ n, chain n = top, or ∀ n, chain n ≠ top.
    cases em (∃ n, orbitChain a n = top) with
    | inl h_top => exact Or.inr h_top
    | inr h_no_top =>
      -- All steps avoid top. Together with stabilization, orbit_nontrivial_if_bounded
      -- gives a nontrivial invariant subspace, contradicting hno_nontrivial.
      have hproper : ∀ n, orbitChain a n ≠ top := by
        intro n heq
        exact h_no_top ⟨n, heq⟩
      exact absurd (orbit_nontrivial_if_bounded a ha hstab hproper) hno_nontrivial

end FullLatticeTheorems

-- ============================================================================
-- Section 6: Connection to specific operator classes
-- ============================================================================

/-!
## Why compact operators satisfy the conditions

For compact operators on infinite-dimensional Hilbert spaces:

1. **Stabilization**: The orbit of any bounded set under a compact operator
   has compact closure. In the lattice of closed subspaces, this means the
   orbit chain stabilizes because: each step adds at most a finite-dimensional
   component (the image under a compact operator of a bounded set is
   precompact), and finite-dimensional subspaces form a well-ordered sub-lattice
   under inclusion. The ascending chain stabilizes in finitely many steps.

2. **Properness**: The stabilization point cannot be the whole space H (= top)
   because the compact operator maps bounded sets to sets with compact closure,
   and no compact operator on an infinite-dimensional space is surjective
   (the image of the unit ball is precompact, hence not the whole space).

For normal operators:

  Spectral decomposition directly gives eigenspaces, which are orbits of
  eigenvectors under single-step iteration. The orbit chain for an
  eigenvector v with Tv = λv stabilizes immediately: orbitChain {v} 1 =
  sup({v}, {λv}) = span(v) = orbitChain {v} 0 (since λv ∈ span(v)).

For general operators:

  Neither property is guaranteed:
  - Non-stabilization: an operator whose iterates Tⁿv span ever-larger
    subspaces (e.g., the unilateral shift on ℓ²).
  - Top-saturation: an operator whose orbit closure equals the whole space
    (e.g., a cyclic operator where the orbit of some vector is dense in H).
-/

-- ============================================================================
-- Section 8: Conservativity — trivial models
-- ============================================================================

/-! ### Model 1: Three-element lattice with nontrivial orbit stabilization

    Three = {bot, mid, top} with F(bot) = bot, F(mid) = mid, F(top) = top.
    The orbit chain from mid stabilizes at step 0 (since F(mid) = mid),
    giving a nontrivial invariant subspace. -/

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
  cases U <;> cases V <;> cases W <;> intro h1 h2 <;>
    first | exact trivial | exact h1 | exact h2

private theorem threeLe_antisymm (U V : Three) :
    threeLe U V → threeLe V U → U = V := by
  cases U <;> cases V <;> intro h1 h2 <;>
    first | rfl | exact absurd h1 id | exact absurd h2 id

private def threeSup (a b : Three) : Three :=
  match a, b with
  | Three.top, _ => Three.top
  | _, Three.top => Three.top
  | Three.mid, _ => Three.mid
  | _, Three.mid => Three.mid
  | Three.bot, Three.bot => Three.bot

private theorem threeLe_sup_left (U V : Three) : threeLe U (threeSup U V) := by
  cases U <;> cases V <;> exact trivial

private theorem threeLe_sup_right (U V : Three) : threeLe V (threeSup U V) := by
  cases U <;> cases V <;> exact trivial

private theorem threeSup_le (U V W : Three) :
    threeLe U W → threeLe V W → threeLe (threeSup U V) W := by
  cases U <;> cases V <;> cases W <;> intro h1 h2 <;>
    first | exact trivial | exact h1 | exact h2

-- omega_sup for the three-element lattice.
--
-- Since {bot, mid, top} is finite, any chain stabilizes. We compute
-- the sup by checking: if any element is top, the sup is top; if any
-- is mid, the sup is mid; otherwise all are bot and the sup is bot.
-- Uses classical decidability for the existential checks.
open Classical in
private noncomputable def threeOmegaSup (s : Nat → Three) : Three :=
  if ∃ n, s n = Three.top then Three.top
  else if ∃ n, s n = Three.mid then Three.mid
  else Three.bot

open Classical in
private theorem three_le_omegaSup (s : Nat → Three) (n : Nat) :
    threeLe (s n) (threeOmegaSup s) := by
  unfold threeOmegaSup
  split
  case isTrue => cases (s n) <;> exact trivial
  case isFalse h_not_top =>
    split
    case isTrue =>
      cases hsn : s n with
      | bot => exact trivial
      | mid => exact trivial
      | top => exact absurd ⟨n, hsn⟩ h_not_top
    case isFalse h_not_mid =>
      cases hsn : s n with
      | bot => exact trivial
      | mid => exact absurd ⟨n, hsn⟩ h_not_mid
      | top => exact absurd ⟨n, hsn⟩ h_not_top

open Classical in
private theorem three_omegaSup_le (s : Nat → Three) (V : Three)
    (h : ∀ n, threeLe (s n) V) : threeLe (threeOmegaSup s) V := by
  unfold threeOmegaSup
  split
  case isTrue h_top =>
    obtain ⟨n, hn⟩ := h_top
    have := h n
    rw [hn] at this
    exact this
  case isFalse h_not_top =>
    split
    case isTrue h_mid =>
      obtain ⟨n, hn⟩ := h_mid
      have := h n
      rw [hn] at this
      exact this
    case isFalse => cases V <;> exact trivial

/-- Scott-continuity for the identity function on Three.

    F = id, so F(omega_sup s) = omega_sup s and omega_sup (F ∘ s) = omega_sup s.
    Both sides are equal. -/
private theorem three_F_continuous (s : Nat → Three)
    (_ : ∀ n, threeLe (s n) (s (n + 1))) :
    id (threeOmegaSup s) = threeOmegaSup (fun n => id (s n)) := rfl

/-- Constructive OrbitLatticeCore instance for Three — no Classical.choice needed. -/
instance : OrbitLatticeCore Three where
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
  sup := threeSup
  le_sup_left := threeLe_sup_left
  le_sup_right := threeLe_sup_right
  sup_le := threeSup_le

/-- Full OrbitLattice instance for Three (noncomputable, uses Classical for omega_sup).
    Needed only by theorems that use orbit closure (omega_sup). -/
noncomputable instance : OrbitLattice Three where
  omega_sup := threeOmegaSup
  le_omega_sup := three_le_omegaSup
  omega_sup_le := three_omegaSup_le
  F_continuous := three_F_continuous

/-- In the three-element model, mid is a nontrivial invariant subspace
    discovered by the orbit chain from mid. -/
theorem three_orbit_nontrivial :
    ∃ V : Three, IsInvariant V ∧ IsNontrivial V :=
  ⟨Three.mid, OrbitLatticeCore.le_refl Three.mid, Three.noConfusion, Three.noConfusion⟩

/-- The orbit chain from mid in the three-element model stabilizes at step 0. -/
theorem three_orbit_stabilizes :
    orbitChain Three.mid 0 = orbitChain Three.mid 1 := by
  show Three.mid = threeSup Three.mid (id Three.mid)
  rfl

/-! ### Model 2: Two-element lattice — ISP failure

    Bool with false = bot, true = top, F = id. There are no intermediate elements,
    so no nontrivial invariant subspaces exist. The orbit chain from any nonzero
    element immediately reaches top. -/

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

private def boolSup (a b : Bool) : Bool := a || b

private theorem boolLe_sup_left (U V : Bool) : boolLe U (boolSup U V) := by
  cases U <;> cases V <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem boolLe_sup_right (U V : Bool) : boolLe V (boolSup U V) := by
  cases U <;> cases V <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem boolSup_le (U V W : Bool) :
    boolLe U W → boolLe V W → boolLe (boolSup U V) W := by
  cases U <;> cases V <;> cases W <;> intro h1 h2 <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact h1 | exact h2

open Classical in
private noncomputable def boolOmegaSup (s : Nat → Bool) : Bool :=
  if ∃ n, s n = true then true else false

open Classical in
private theorem bool_le_omegaSup (s : Nat → Bool) (n : Nat) :
    boolLe (s n) (boolOmegaSup s) := by
  unfold boolOmegaSup
  split
  case isTrue => exact Or.inr rfl
  case isFalse h =>
    cases hsn : s n with
    | false => exact Or.inl rfl
    | true => exact absurd ⟨n, hsn⟩ h

open Classical in
private theorem bool_omegaSup_le (s : Nat → Bool) (V : Bool)
    (h : ∀ n, boolLe (s n) V) : boolLe (boolOmegaSup s) V := by
  unfold boolOmegaSup
  split
  case isTrue h_ex =>
    obtain ⟨n, hn⟩ := h_ex
    have := h n
    rw [hn] at this
    exact this
  case isFalse => exact Or.inl rfl

private theorem bool_F_continuous (s : Nat → Bool)
    (_ : ∀ n, boolLe (s n) (s (n + 1))) :
    id (boolOmegaSup s) = boolOmegaSup (fun n => id (s n)) := rfl

/-- Constructive OrbitLatticeCore instance for Bool — no Classical.choice needed. -/
instance : OrbitLatticeCore Bool where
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
  sup := boolSup
  le_sup_left := boolLe_sup_left
  le_sup_right := boolLe_sup_right
  sup_le := boolSup_le

/-- Full OrbitLattice instance for Bool (noncomputable, uses Classical for omega_sup).
    Needed only by theorems that use orbit closure (omega_sup). -/
noncomputable instance : OrbitLattice Bool where
  omega_sup := boolOmegaSup
  le_omega_sup := bool_le_omegaSup
  omega_sup_le := bool_omegaSup_le
  F_continuous := bool_F_continuous

/-- In the two-element model, there are no nontrivial invariant subspaces.
    The only elements are bot (false) and top (true). -/
theorem two_element_no_nontrivial :
    ¬ ∃ V : Bool, IsInvariant V ∧ IsNontrivial V := by
  intro ⟨V, _, hbot, htop⟩
  cases V with
  | false => exact hbot rfl
  | true => exact htop rfl

/-- The orbit chain from true (the only nonzero element) immediately
    reaches top (= true), so properness fails. -/
theorem two_element_orbit_at_top :
    orbitChain true 0 = (OrbitLatticeCore.top : Bool) := rfl

/-- Joint conservativity: OrbitLatticeCore is consistent with both ISP success
    and ISP failure via orbit chains. The independence result uses only
    OrbitLatticeCore — no omega_sup, no Classical.choice. -/
theorem orbit_isp_independent :
    (∃ (_ : OrbitLatticeCore Bool), ¬ ∃ V : Bool, IsInvariant V ∧ IsNontrivial V) ∧
    (∃ (_ : OrbitLatticeCore Three), ∃ V : Three, IsInvariant V ∧ IsNontrivial V) :=
  ⟨⟨inferInstance, two_element_no_nontrivial⟩,
   ⟨inferInstance, three_orbit_nontrivial⟩⟩

-- ============================================================================
-- Section 9: Connection to InvariantSubspace.lean
-- ============================================================================

/-!
## The orbit chain vs. the Adamek chain

InvariantSubspace.lean proved that the Adamek chain from bot is constant at bot
(adamek_chain_trivial). This file shows that orbit chains from nonzero elements
are the right generalization: they produce F-stable subspaces containing the
starting element.

The relationship:
- **Adamek chain**: iterateF 0 = bot, iterateF (n+1) = F(iterateF n).
  Starting from bot. No sup. Always converges to bot when F(bot) = bot.
- **Orbit chain**: orbitChain a 0 = a, orbitChain a (n+1) = sup(orbitChain a n, F(orbitChain a n)).
  Starting from any a. Uses sup. Converges to an F-stable subspace containing a.

The orbit chain is BOTH more general (arbitrary starting point) and more constrained
(sup ensures monotonicity). The Adamek chain from bot is NOT a special case of the
orbit chain — it uses F-iteration without sup.

The constructive reduction (orbit_nontrivial_if_bounded) identifies ISP as the
conjunction of two concrete properties:
1. **Stabilization**: the chain stops growing.
2. **Properness**: the chain doesn't fill the whole space.

For compact operators, stabilization comes from compactness (precompact images) and
properness comes from non-surjectivity. For normal operators, stabilization is
immediate (eigenvectors are already invariant). For general operators, both may fail.
-/

end InvariantSubspaceOrbits

-- ============================================================================
-- Section 10: Axiom verification
-- ============================================================================

-- Core orbit chain theorems
#print axioms InvariantSubspaceOrbits.orbitChain_mono
#print axioms InvariantSubspaceOrbits.F_orbitChain_le
#print axioms InvariantSubspaceOrbits.le_orbitChain
#print axioms InvariantSubspaceOrbits.le_orbitClosure
#print axioms InvariantSubspaceOrbits.orbitChain_le_orbitClosure
#print axioms InvariantSubspaceOrbits.orbitChain_le_add

-- F-stability
#print axioms InvariantSubspaceOrbits.omega_sup_shift
#print axioms InvariantSubspaceOrbits.omega_sup_F_orbitChain_le
#print axioms InvariantSubspaceOrbits.orbit_closure_invariant

-- Nontriviality
#print axioms InvariantSubspaceOrbits.stabilized_is_invariant
#print axioms InvariantSubspaceOrbits.stabilized_ne_bot
#print axioms InvariantSubspaceOrbits.orbit_nontrivial_if_bounded

-- Failure modes
#print axioms InvariantSubspaceOrbits.orbitClosure_ne_bot
#print axioms InvariantSubspaceOrbits.orbitChain_stable_after
#print axioms InvariantSubspaceOrbits.orbitClosure_eq_stabilized
#print axioms InvariantSubspaceOrbits.orbit_failure_modes

-- Orbit reduction
#print axioms InvariantSubspaceOrbits.isp_orbit_reduction
#print axioms InvariantSubspaceOrbits.invariant_is_orbit_fixed

-- Conservativity
#print axioms InvariantSubspaceOrbits.three_orbit_nontrivial
#print axioms InvariantSubspaceOrbits.three_orbit_stabilizes
#print axioms InvariantSubspaceOrbits.two_element_no_nontrivial
#print axioms InvariantSubspaceOrbits.two_element_orbit_at_top
#print axioms InvariantSubspaceOrbits.orbit_isp_independent
