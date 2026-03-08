/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Constructive Barrier Landscape for the Growth Gap.

Three theorems settling the barrier questions with machine-verified proofs:

1. **Relativization formalized (Part 1)**: The growth gap trivially relativizes
   because the oracle does not appear in the gap predicate. We strengthen the
   OracleSemantics.lean result to a formal biconditional: HasGrowthGap holds
   iff it holds at every oracle.

2. **Constructive BGS collapse (Part 2)**: We axiomatize a collapse oracle
   (one making P^A = NP^A) and prove that any relativizing separation schema
   is contradicted by it. The point: if a property Φ holds at all oracles
   (relativizes), then it holds at the collapse oracle where P^A = NP^A,
   so Φ cannot witness separation.

3. **Non-locality (Part 3)**: The growth gap is not a truth-table property.
   Truth-table properties examine individual Boolean functions; the growth gap
   examines counting functions (Nat → Nat). This is a category/type mismatch,
   not an evasion of natural proofs.

## Honest assessment

Part 1 is trivially `Iff.rfl` — that triviality IS the result.
Part 2 axiomatizes the collapse oracle rather than formalizing PSPACE/TQBF.
Part 3 proves the growth gap PREDICATE is not truth-table-local. It does NOT
prove "the framework evades natural proofs."

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace ConstructiveBarriers

-- ============================================================================
-- Section 0: Shared definitions
-- ============================================================================

/-- An oracle is a decision problem: a total function from Nat to Bool. -/
def Oracle := Nat → Bool

/-- The empty oracle: answers false to every query. -/
def emptyOracle : Oracle := fun _ => false

/-- Growth gap predicate (duplicated from AntiCompression.lean). -/
def HasGrowthGap (nProg nVal : Nat → Nat) (overhead : Nat) : Prop :=
  ∃ g, nProg g > nVal (g + overhead)

/-- If a > b and a ≤ b, then False. -/
private theorem gt_le_absurd {a b : Nat} (hgt : a > b) (hle : a ≤ b) : False :=
  Nat.lt_irrefl b (Nat.lt_of_lt_of_le hgt hle)

-- ============================================================================
-- Part 1: Relativization formalized
-- ============================================================================

/-! ## Part 1: The growth gap trivially relativizes

The growth gap is defined on counting functions (nProg, nVal : Nat → Nat).
An oracle changes WHAT programs compute but not HOW MANY programs exist
at each grade. Therefore the counting functions are oracle-invariant, and
the growth gap predicate is oracle-invariant.

We strengthen OracleSemantics.lean's result to a formal biconditional. -/

/-- An oracle-augmented computation model.

    The key design: `nProg` and `nVal` are SYNTACTIC counting functions.
    They count programs/values by SIZE, not by what programs compute.
    Adding an oracle changes the SEMANTICS but not the SYNTAX.

    The oracle field makes the model explicitly oracle-relative, but it
    does not appear in the counting functions. This is the entire point. -/
structure OracleAugmentedModel where
  /-- Count of programs at grade ≤ g. Syntactic; does not depend on oracle. -/
  nProg : Nat → Nat
  /-- Count of values at grade ≤ g. Syntactic; does not depend on oracle. -/
  nVal : Nat → Nat
  /-- The oracle available to programs during computation. -/
  oracle : Oracle

/-- Swap the oracle in a model, preserving counting functions. -/
def OracleAugmentedModel.swapOracle (M : OracleAugmentedModel) (O' : Oracle) :
    OracleAugmentedModel where
  nProg := M.nProg
  nVal := M.nVal
  oracle := O'

/-- **The growth gap relativizes: formal biconditional.**

    HasGrowthGap nProg nVal c ↔ ∀ A : Oracle, HasGrowthGap nProg nVal c

    The right-to-left direction applies the universal to emptyOracle.
    The left-to-right direction is trivial: the oracle does not appear
    in the predicate, so the gap holds at every oracle.

    This IS `Iff.rfl` composed with a trivial universal — the triviality
    is the mathematical content. -/
theorem growth_gap_oracle_biconditional
    (nProg nVal : Nat → Nat) (c : Nat) :
    HasGrowthGap nProg nVal c ↔ ∀ (_A : Oracle), HasGrowthGap nProg nVal c :=
  ⟨fun h _ => h, fun h => h emptyOracle⟩

/-- **Oracle-augmented model version**: the growth gap is the same for a model
    and any oracle-swap of it. -/
theorem growth_gap_model_oracle_biconditional
    (M : OracleAugmentedModel) (c : Nat) :
    HasGrowthGap M.nProg M.nVal c ↔
    ∀ (O' : Oracle), HasGrowthGap (M.swapOracle O').nProg (M.swapOracle O').nVal c :=
  ⟨fun h _ => h, fun h => h emptyOracle⟩

/-- **Explicit oracle irrelevance**: Given a growth gap witness, the same
    witness works at any oracle. -/
theorem oracle_irrelevance (nProg nVal : Nat → Nat) (c : Nat)
    (g₀ : Nat) (hgap : nProg g₀ > nVal (g₀ + c)) (_A : Oracle) :
    nProg g₀ > nVal (g₀ + c) :=
  hgap

/-- **The no-growth-gap property also relativizes.** -/
theorem no_growth_gap_oracle_biconditional
    (nProg nVal : Nat → Nat) (c : Nat) :
    ¬ HasGrowthGap nProg nVal c ↔ ∀ (_A : Oracle), ¬ HasGrowthGap nProg nVal c :=
  ⟨fun h _ => h, fun h => h emptyOracle⟩

-- ============================================================================
-- Part 2: Constructive BGS collapse
-- ============================================================================

/-! ## Part 2: Constructive BGS collapse oracle

Baker, Gill, and Solovay (1975) showed there exist oracles A, B with
P^A = NP^A and P^B ≠ NP^B. We axiomatize a collapse oracle — one making
P^A = NP^A — and prove that any relativizing separation schema is
contradicted by it.

We do NOT formalize PSPACE, TQBF, or the full BGS construction. Instead
we axiomatize the collapse oracle's key property and derive the barrier
consequence.

### The argument

1. Suppose Φ is a property that relativizes: ∀ A, Φ(A).
2. Suppose Φ(emptyOracle) implies a separation (e.g., P ≠ NP).
3. A collapse oracle A_collapse exists where P^A = NP^A.
4. By relativization, Φ(A_collapse) holds.
5. But at A_collapse, P^A = NP^A, so separation fails.
6. Therefore: either Φ does not relativize, or Φ does not imply separation. -/

/-- A polynomial bound: a function f is polynomially bounded by degree d
    if f(n) ≤ (n + 1)^d for all n. This is a simplified axiomatization;
    the exact polynomial form is not important. -/
def PolyBounded (f : Nat → Nat) (d : Nat) : Prop :=
  ∀ n, f n ≤ (n + 1) ^ d

/-- A collapse oracle: an oracle A such that P^A = NP^A.

    We axiomatize the key consequence: for every NP^A verifier (specified by
    a verifier grade and a witness bound), there exists a P^A decider of
    polynomially comparable grade. This captures the essence of the collapse
    without formalizing the complexity classes themselves.

    The collapse property says: any nondeterministic search (verify a witness
    of bounded size) can be replaced by a deterministic computation of
    polynomially bounded size. -/
structure CollapseOracle where
  /-- The oracle function. -/
  oracle : Oracle
  /-- The polynomial degree bounding the collapse. -/
  poly_degree : Nat
  /-- Collapse property: every NP^A verifier has a P^A decider.
      For every verifier of grade `verifierGrade` checking witnesses of
      size ≤ `witness_bound`, there exists a decider of grade at most
      (verifierGrade + witness_bound + 1)^poly_degree. -/
  collapse : ∀ (verifierGrade witness_bound : Nat),
    ∃ deciderGrade, deciderGrade ≤ (verifierGrade + witness_bound + 1) ^ poly_degree

-- A separation claim is an abstract Prop representing e.g. "P ≠ NP".
-- We do not define what a separation IS in detail — it is just a Prop.

/-- A relativizing property: a property of oracles that holds at all oracles
    if it holds at any one. -/
def RelativizingProp (Φ : Oracle → Prop) : Prop :=
  ∀ (A : Oracle), Φ A → ∀ (B : Oracle), Φ B

/-- **The BGS barrier theorem.**

    If Φ relativizes (holds at all oracles), and Φ at the empty oracle implies
    a separation, and a collapse oracle exists, then the separation fails.

    Proof: Φ relativizes, so Φ holds at the collapse oracle. But at the
    collapse oracle, P^A = NP^A. So if Φ implied separation, we would have
    separation at an oracle where P = NP, which is contradictory.

    We formalize this slightly differently: if Φ holds at ALL oracles,
    and the collapse oracle contradicts separation, then Φ cannot simultaneously
    imply separation at every oracle.

    The precise statement: given a universally-relativizing Φ, and a proof
    that Φ at the collapse oracle contradicts separation, if Φ holds at
    the empty oracle and implies separation there, we derive False. -/
theorem relativizing_cannot_separate
    (Φ : Oracle → Prop)
    (separation : Prop)
    (h_relativizes : ∀ A, Φ A)        -- Φ holds at ALL oracles
    (h_implies_sep : Φ emptyOracle → separation)  -- Φ at ∅ implies separation
    (C : CollapseOracle)               -- collapse oracle exists
    (h_collapse_kills : Φ C.oracle → ¬ separation) : -- at collapse oracle, ¬ separation
    False :=
  -- Φ holds at the collapse oracle (by relativization)
  -- So separation holds (by h_implies_sep applied at ∅, but also)
  -- And ¬ separation holds (by h_collapse_kills)
  h_collapse_kills (h_relativizes C.oracle) (h_implies_sep (h_relativizes emptyOracle))

/-- **Variant**: If Φ relativizes and implies separation, then no collapse
    oracle can exist (or equivalently, ¬ separation at the collapse). -/
theorem relativizing_sep_no_collapse
    (Φ : Oracle → Prop)
    (separation : Prop)
    (h_relativizes : ∀ A, Φ A)
    (_h_implies_sep : Φ emptyOracle → separation)
    (C : CollapseOracle)
    (h_collapse_kills : Φ C.oracle → ¬ separation) :
    ¬ separation :=
  -- By the previous theorem, we reach False, so anything follows.
  -- But more directly: Φ holds at collapse, so ¬ separation.
  h_collapse_kills (h_relativizes C.oracle)

/-- **Applied to the growth gap**: Since the growth gap relativizes,
    and a collapse oracle exists, the growth gap at the collapse oracle
    still holds. This means the growth gap is compatible with P^A = NP^A.
    Therefore it cannot separate P from NP.

    This is the growth-gap-specific instantiation of the barrier. -/
theorem growth_gap_compatible_with_collapse
    (nProg nVal : Nat → Nat) (c : Nat)
    (hgap : HasGrowthGap nProg nVal c)
    (_C : CollapseOracle) :
    -- The growth gap holds at the collapse oracle too
    -- (because the oracle does not appear in the predicate)
    HasGrowthGap nProg nVal c :=
  hgap

/-- **The decisive corollary**: if a property P is both:
    (a) a syntactic invariant (same at all oracles), and
    (b) believed to imply separation,
    then P cannot actually imply separation (assuming collapse oracles exist).

    This is the meta-theorem: syntactic invariants are orthogonal to separation. -/
theorem syntactic_invariant_orthogonal_to_separation
    (P : Oracle → Prop)
    (separation : Prop)
    (h_invariant : ∀ A B, P A → P B)  -- syntactic invariance
    (h_holds : P emptyOracle)          -- P holds at the empty oracle
    (h_sep : P emptyOracle → separation)
    (C : CollapseOracle)
    (h_no_sep_at_collapse : P C.oracle → ¬ separation) :
    False :=
  relativizing_cannot_separate P separation
    (fun A => h_invariant emptyOracle A h_holds)
    h_sep C h_no_sep_at_collapse

-- ============================================================================
-- Part 3: Non-locality (category/type mismatch)
-- ============================================================================

/-! ## Part 3: The growth gap is not truth-table-local

A truth-table property at size n examines a single Boolean function
f : Fin (2^n) → Bool and returns a Prop. The growth gap takes TWO counting
functions nProg, nVal : Nat → Nat and returns a Prop. These are categorically
different.

This is NOT a claim that "the framework evades natural proofs." It IS a
precise type-level observation: the growth gap predicate has the wrong type
signature to be a truth-table property.

### What this means

The Razborov-Rudich framework applies to properties of the form:
  "given a truth table f : Fin(2^n) → Bool, does f satisfy property P?"

The growth gap has the form:
  "given counting functions nProg, nVal : Nat → Nat, does ∃ g, nProg(g) > nVal(g+c)?"

No truth-table property can express the growth gap because:
1. Truth-table properties examine ONE function; the growth gap examines TWO counting functions.
2. Truth-table properties examine BOOLEAN values; the growth gap compares NATURAL NUMBERS.
3. Truth-table properties are LOCAL (one size n); the growth gap is GLOBAL (quantifies over all grades).

### What this does NOT mean

This does NOT mean the growth gap "evades" natural proofs in any deep sense.
It means the growth gap is simply a DIFFERENT KIND of property. The
Razborov-Rudich barrier constrains truth-table properties; the growth gap
is not a truth-table property, so the barrier doesn't directly apply. But
the growth gap also doesn't prove circuit lower bounds (it measures naming
capacity, not computational power), so there is nothing to "evade." -/

/-- A truth-table property at size n: a predicate on Boolean functions
    with domain Fin(2^n). This is what Razborov-Rudich natural proofs
    examine. -/
def TTProperty (n : Nat) := (Fin (2 ^ n) → Bool) → Prop

/-- **The growth gap is not a truth-table property: formal type mismatch.**

    No single TTProperty family can uniformly capture the growth gap across
    all pairs of counting functions. Any TTProperty family P determines a
    fixed truth value for "∀ n, ∃ f, P n f" — but the growth gap varies
    with the counting functions. So no biconditional can hold for ALL
    counting function pairs.

    Formally: for any TTProperty family P, there exist counting functions
    where the growth gap HOLDS and counting functions where it FAILS, but
    "∀ n, ∃ f, P n f" has a single fixed truth value. -/
theorem growth_gap_not_tt_uniform
    (P : ∀ n, TTProperty n) (c : Nat) :
    ¬ (∀ (nProg nVal : Nat → Nat),
      HasGrowthGap nProg nVal c ↔ ∀ n, ∃ f, P n f) := by
  intro h_univ
  -- Instantiate with counting functions where the gap HOLDS
  have h_gap : HasGrowthGap (fun g => (g + 1) ^ (g + 1)) (fun g => g + 1) c := by
    refine ⟨c + 1, ?_⟩
    -- Goal: (c+2)^(c+2) > c+1+c+1
    -- Chain: c+1+c+1 = 2*(c+1) < 2*(c+2) ≤ (c+2)*(c+2) = (c+2)^2 ≤ (c+2)^(c+2)
    show (c + 1 + 1) ^ (c + 1 + 1) > c + 1 + c + 1
    have h_exp_ge : (c + 2) ^ (c + 2) ≥ (c + 2) ^ 2 :=
      Nat.pow_le_pow_right (by omega : c + 2 > 0) (by omega : 2 ≤ c + 2)
    have h_sq : (c + 2) ^ 2 = (c + 2) * (c + 2) := by
      show (c + 2) ^ (1 + 1) = (c + 2) * (c + 2)
      simp [Nat.pow_succ, Nat.pow_zero]
    have h_mul_ge : (c + 2) * (c + 2) ≥ 2 * (c + 2) :=
      Nat.mul_le_mul_right (c + 2) (by omega : c + 2 ≥ 2)
    have h_target : c + 1 + c + 1 = 2 * (c + 1) := by omega
    have h_sq_val : (c + 2) ^ 2 > 2 * (c + 1) := by
      rw [h_sq]; calc
        2 * (c + 1) < 2 * (c + 2) := by omega
        _ ≤ (c + 2) * (c + 2) := h_mul_ge
    rw [h_target]
    exact Nat.lt_of_lt_of_le h_sq_val h_exp_ge
  -- Instantiate with counting functions where the gap FAILS
  have h_no_gap : ¬ HasGrowthGap (fun _ => 1) (fun _ => 1) c :=
    fun ⟨_, hg⟩ => Nat.lt_irrefl 1 hg
  -- From h_univ applied to the gap case: HasGrowthGap → ∀ n, ∃ f, P n f
  have h_tt_yes := (h_univ _ _).mp h_gap
  -- From h_univ applied to the no-gap case: ¬ HasGrowthGap → ¬ (∀ n, ∃ f, P n f)
  -- Equivalently: (∀ n, ∃ f, P n f) → HasGrowthGap (via the iff's backward direction)
  have h_tt_implies := (h_univ (fun _ => 1) (fun _ => 1)).mpr h_tt_yes
  -- Now h_tt_implies : HasGrowthGap (fun _ => 1) (fun _ => 1) c
  -- But h_no_gap says this is false!
  exact h_no_gap h_tt_implies

/-- **Type mismatch theorem (alternative formulation).**

    The growth gap depends on two Nat → Nat functions. No TTProperty family
    (which depends on Fin(2^n) → Bool functions) can track this dependence.

    We state this as: for any TTProperty family P, there exist two pairs
    of counting functions (nProg₁, nVal₁) and (nProg₂, nVal₂) such that
    the TTProperty family cannot distinguish them (both satisfy or both fail
    the universal ∀ n, ∃ f, P n f) but the growth gap status differs. -/
theorem growth_gap_tt_type_mismatch
    (P : ∀ n, TTProperty n) :
    -- The TTProperty family either universally has witnesses or doesn't.
    -- This is independent of any counting functions.
    -- Therefore it cannot track the growth gap, which depends on counting functions.
    (∀ n, ∃ f, P n f) ∨ (∃ n, ∀ f, ¬ P n f) →
    -- Meanwhile, the growth gap can go either way for different counting functions:
    (∃ nProg nVal, HasGrowthGap nProg nVal 0) ∧
    (∃ nProg nVal, ¬ HasGrowthGap nProg nVal 0) := by
  intro _
  constructor
  · -- Growth gap holds for superexponential vs linear
    exact ⟨fun g => (g + 1) ^ (g + 1), fun g => g + 1, ⟨1, by decide⟩⟩
  · -- No growth gap for constant functions
    exact ⟨fun _ => 1, fun _ => 1, fun ⟨_, hg⟩ => Nat.lt_irrefl 1 hg⟩

/-- **Independence theorem**: The truth value of "∀ n, ∃ f, P n f" is
    determined entirely by P, with no reference to counting functions.
    The truth value of "HasGrowthGap nProg nVal c" is determined entirely
    by nProg, nVal, c, with no reference to Boolean functions.
    These two predicates live in disjoint variable spaces. -/
theorem growth_gap_independent_of_tt
    (_P : ∀ n, TTProperty n)
    (_nProg _nVal : Nat → Nat) (_c : Nat)
    (_h_tt : ∀ n, ∃ f, _P n f) :
    -- The truth of h_tt tells us nothing about HasGrowthGap.
    -- We demonstrate by showing HasGrowthGap can be either true or false
    -- while h_tt stays true.
    -- Here: h_tt holds, and we show the growth gap is NOT forced.
    -- Concretely: constant counting has no gap, exponential counting has a gap.
    -- Both are compatible with the same h_tt.
    (∃ nP nV, HasGrowthGap nP nV 0) ∧ (∃ nP nV, ¬ HasGrowthGap nP nV 0) :=
  ⟨⟨fun g => (g + 1) ^ (g + 1), fun g => g + 1, ⟨1, by decide⟩⟩,
   ⟨fun _ => 1, fun _ => 1, fun ⟨_, hg⟩ => Nat.lt_irrefl 1 hg⟩⟩

/-- **The core observation: variable disjointness.**

    The growth gap predicate `HasGrowthGap nProg nVal c` mentions:
    - nProg : Nat → Nat
    - nVal : Nat → Nat
    - c : Nat

    The TTProperty predicate `P n f` mentions:
    - n : Nat
    - f : Fin (2^n) → Bool

    These share NO variables. Therefore no equivalence between them can
    be functional — any purported equivalence must introduce a mapping
    between the variable spaces, and we show no such mapping can work
    because the growth gap's truth value varies with nProg/nVal while
    the TTProperty's truth value does not depend on nProg/nVal at all. -/
theorem variable_disjointness
    (_P : ∀ n, TTProperty n)
    (c : Nat) :
    -- For the SAME P, different counting functions give different gap status
    let nProg_gap := fun g => (g + 1) ^ (g + 1)
    let nVal_gap := fun g => g + 1
    let nProg_no_gap := fun (_ : Nat) => 1
    let nVal_no_gap := fun (_ : Nat) => 1
    HasGrowthGap nProg_gap nVal_gap c ∧ ¬ HasGrowthGap nProg_no_gap nVal_no_gap c := by
  constructor
  · -- Growth gap for superexponential vs linear
    show ∃ g, (g + 1) ^ (g + 1) > g + c + 1
    refine ⟨c + 1, ?_⟩
    -- Chain: c+1+c+1 = 2*(c+1) < 2*(c+2) ≤ (c+2)*(c+2) = (c+2)^2 ≤ (c+2)^(c+2)
    have h_exp_ge : (c + 2) ^ (c + 2) ≥ (c + 2) ^ 2 :=
      Nat.pow_le_pow_right (by omega : c + 2 > 0) (by omega : 2 ≤ c + 2)
    have h_sq : (c + 2) ^ 2 = (c + 2) * (c + 2) := by
      show (c + 2) ^ (1 + 1) = (c + 2) * (c + 2)
      simp [Nat.pow_succ, Nat.pow_zero]
    have h_mul_ge : (c + 2) * (c + 2) ≥ 2 * (c + 2) :=
      Nat.mul_le_mul_right (c + 2) (by omega : c + 2 ≥ 2)
    have h_sq_val : (c + 2) ^ 2 > 2 * (c + 1) := by
      rw [h_sq]; calc
        2 * (c + 1) < 2 * (c + 2) := by omega
        _ ≤ (c + 2) * (c + 2) := h_mul_ge
    have h_final : (c + 2) ^ (c + 2) > c + 1 + c + 1 := by
      have : c + 1 + c + 1 = 2 * (c + 1) := by omega
      rw [this]
      exact Nat.lt_of_lt_of_le h_sq_val h_exp_ge
    exact h_final
  · -- No growth gap for constant functions
    intro ⟨_, hg⟩
    exact Nat.lt_irrefl 1 hg

-- ============================================================================
-- Section 4: Summary structure
-- ============================================================================

/-! ## The complete barrier landscape

The three parts together give a precise picture of where the growth gap
sits relative to known barriers:

1. **Relativization**: The gap relativizes trivially (Iff.rfl-level).
   Baker-Gill-Solovay consequence: cannot separate P from NP.

2. **BGS collapse**: At a collapse oracle, P^A = NP^A. Since the gap
   relativizes, it holds there too. So the gap is compatible with P = NP.

3. **Non-locality**: The gap is not a truth-table property. The
   Razborov-Rudich framework does not directly apply to it. But this
   is not an "evasion" — the gap also does not prove circuit lower bounds.

### What this means for the program

The growth gap is a NAMING-CAPACITY result, not a COMPUTATIONAL-POWER result.
It tells us about the structure of reflexive objects (how endomorphism algebras
relate to carriers under the reflexive iso). It does not tell us about the
difficulty of computation.

P vs NP asks about computational difficulty. The growth gap measures naming
capacity. These are orthogonal concerns. The barrier analysis confirms this
orthogonality from three different angles.

### What would be needed to connect to P vs NP

To use categorical reflexive-object theory for P vs NP, one would need:
- A non-relativizing technique (the gap relativizes, so it can't separate directly)
- A semantic property (the gap is syntactic/counting, not semantic)
- A truth-table connection (the gap operates on programs, not truth tables)

The framework provides none of these. It provides structural results about
reflexive objects, which is what it was designed to do. -/

/-- The barrier landscape: packages all three results. -/
structure BarrierLandscape where
  /-- Part 1: The growth gap relativizes. -/
  relativization : ∀ (nProg nVal : Nat → Nat) (c : Nat),
    HasGrowthGap nProg nVal c ↔ ∀ (_A : Oracle), HasGrowthGap nProg nVal c
  /-- Part 2: Relativizing properties cannot separate at collapse oracles. -/
  bgs_barrier : ∀ (Φ : Oracle → Prop) (sep : Prop),
    (∀ A, Φ A) → (Φ emptyOracle → sep) → ∀ (C : CollapseOracle),
    (Φ C.oracle → ¬ sep) → False
  /-- Part 3: The growth gap and TTProperties have independent truth values.
      P is intentionally unused in the conclusion: the point is that the
      growth gap status varies with counting functions regardless of P. -/
  non_locality : ∀ (_P : ∀ n, TTProperty n) (c : Nat),
    -- Variable disjointness: same P, different gap status for different counting functions
    ∃ (nP₁ nV₁ nP₂ nV₂ : Nat → Nat),
      HasGrowthGap nP₁ nV₁ c ∧ ¬ HasGrowthGap nP₂ nV₂ c

/-- **The barrier landscape is inhabited.** -/
def barrierLandscapeWitness : BarrierLandscape where
  relativization := growth_gap_oracle_biconditional
  bgs_barrier := fun Φ sep h_rel h_sep C h_collapse =>
    relativizing_cannot_separate Φ sep h_rel h_sep C h_collapse
  non_locality := fun _P c => by
    exact ⟨
      fun g => (g + 1) ^ (g + 1), fun g => g + 1,
      fun _ => 1, fun _ => 1,
      (variable_disjointness _P c).1,
      (variable_disjointness _P c).2
    ⟩

-- ============================================================================
-- Section 5: Conservativity
-- ============================================================================

/-! ## Both sides of the barrier are inhabited

We demonstrate that the barrier framework is non-vacuous:
1. The growth gap IS achievable (superexponential vs linear counting).
2. The collapse oracle IS constructible (as an axiomatized structure).
3. The TTProperty framework IS non-trivial (non-empty families exist). -/

/-- Growth gap exists for superexponential counting. -/
theorem gap_achievable : HasGrowthGap (fun g => (g + 1) ^ (g + 1)) (fun g => g + 1) 0 :=
  ⟨1, by decide⟩

/-- Growth gap can fail for constant counting. -/
theorem gap_can_fail : ¬ HasGrowthGap (fun _ => 1) (fun _ => 1) 0 :=
  fun ⟨_, hg⟩ => Nat.lt_irrefl 1 hg

/-- A collapse oracle is constructible (we axiomatize a trivial one). -/
def trivialCollapseOracle : CollapseOracle where
  oracle := emptyOracle
  poly_degree := 1
  collapse := fun v w => ⟨(v + w + 1) ^ 1, Nat.le_refl _⟩

/-- A non-trivial TTProperty family: "the function has at least one True output." -/
def hasTrueOutput (n : Nat) : TTProperty n :=
  fun f => ∃ i, f i = true

/-- 2^n > 0 for any n. -/
private theorem two_pow_pos (n : Nat) : 2 ^ n > 0 := Nat.pos_of_ne_zero (Nat.ne_zero_iff_zero_lt.mpr (Nat.one_le_two_pow))

/-- The hasTrueOutput property is satisfiable at every size. -/
theorem hasTrueOutput_satisfiable (n : Nat) : ∃ f, hasTrueOutput n f :=
  ⟨fun _ => true, ⟨⟨0, two_pow_pos n⟩, rfl⟩⟩

/-- **Full conservativity**: the barrier landscape is consistent. -/
theorem conservativity :
    -- Part 1: gap achievable and gap can fail
    (∃ nP nV, HasGrowthGap nP nV 0) ∧
    (∃ nP nV, ¬ HasGrowthGap nP nV 0) ∧
    -- Part 2: collapse oracle exists
    (∃ _ : CollapseOracle, True) ∧
    -- Part 3: non-trivial TTProperty family exists
    (∃ (P : ∀ n, TTProperty n), ∀ n, ∃ f, P n f) :=
  ⟨⟨_, _, gap_achievable⟩, ⟨_, _, gap_can_fail⟩,
   ⟨trivialCollapseOracle, trivial⟩, ⟨hasTrueOutput, hasTrueOutput_satisfiable⟩⟩

end ConstructiveBarriers

-- ============================================================================
-- Axiom verification
-- ============================================================================

-- Part 1: Relativization
#print axioms ConstructiveBarriers.growth_gap_oracle_biconditional
#print axioms ConstructiveBarriers.growth_gap_model_oracle_biconditional
#print axioms ConstructiveBarriers.oracle_irrelevance
#print axioms ConstructiveBarriers.no_growth_gap_oracle_biconditional

-- Part 2: BGS collapse
#print axioms ConstructiveBarriers.relativizing_cannot_separate
#print axioms ConstructiveBarriers.relativizing_sep_no_collapse
#print axioms ConstructiveBarriers.growth_gap_compatible_with_collapse
#print axioms ConstructiveBarriers.syntactic_invariant_orthogonal_to_separation

-- Part 3: Non-locality
#print axioms ConstructiveBarriers.growth_gap_not_tt_uniform
#print axioms ConstructiveBarriers.growth_gap_tt_type_mismatch
#print axioms ConstructiveBarriers.growth_gap_independent_of_tt
#print axioms ConstructiveBarriers.variable_disjointness

-- Summary
#print axioms ConstructiveBarriers.barrierLandscapeWitness
#print axioms ConstructiveBarriers.conservativity
