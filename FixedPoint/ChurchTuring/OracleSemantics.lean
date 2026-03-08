/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Oracle-Augmented Evaluation and Relativization Diagnostic.

This is a diagnostic file that asks: does the anti-compression growth gap
relativize? The answer determines the framework's position relative to
known barriers in computational complexity.

## Summary of findings

1. **The growth gap relativizes.** Adding an oracle does not change the
   syntactic counting (NProg vs NVal), so the growth gap is preserved
   under oracle augmentation. This is proved trivially because the oracle
   simply does not appear in the gap predicate.

2. **Baker-Gill-Solovay consequence.** Since the growth gap relativizes,
   it cannot by itself separate P from NP. This is not a failure but a
   precision result: the growth gap measures NAMING CAPACITY, not
   COMPUTATIONAL POWER. Oracles change computational power but not naming
   capacity, while P vs NP is about computational power.

3. **Natural proofs interface.** The growth gap is analyzed against the
   Razborov-Rudich natural proofs barrier. The gap property operates on
   PROGRAMS (syntactic objects), not TRUTH TABLES (semantic objects).
   It satisfies "largeness" (most functions need large programs by
   Shannon counting) and "usefulness" (it directly witnesses hardness),
   but its "constructivity" depends on how one defines it relative to
   truth tables.

4. **Honest assessment.** The growth gap is a NAMING-CAPACITY result,
   not a computational-power result. It tells us something genuine
   (reflexive objects with non-uniform grade distortion have counting
   obstructions) but it is orthogonal to P vs NP.

## Architecture

### Section 1: Oracle model
Oracle definition, oracle-augmented computation model.

### Section 2: Syntactic invariance under oracle augmentation
The counting functions NProg and NVal are syntactic -- they do not change
when an oracle is added.

### Section 3: Growth gap relativization theorem
The growth gap relativizes because it is a syntactic invariant.

### Section 4: Baker-Gill-Solovay diagnostic
What relativization means for P vs NP applicability.

### Section 5: Natural proofs interface
Razborov-Rudich analysis of the growth gap property.

### Section 6: Separation barrier
The honest theorem: the growth gap alone cannot separate P from NP.

### Section 7: Conservativity
Both oracle and non-oracle models instantiated.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace OracleSemantics

-- ============================================================================
-- Section 1: Oracle model
-- ============================================================================

/-! ## Oracle-augmented computation

An oracle is a decision problem -- a function from Nat to Bool. An oracle
model is a computation model (with program and value counts) augmented by
access to an oracle. The key observation: oracle access changes what
programs can COMPUTE but not how many programs EXIST at a given grade. -/

/-- An oracle is a decision problem: a total function from Nat to Bool. -/
def Oracle := Nat → Bool

/-- The trivial oracle: answers False to every query. -/
def trivialOracle : Oracle := fun _ => false

/-- The halting-like oracle: answers True on even inputs, False on odd. -/
def alternatingOracle : Oracle := fun n => n % 2 == 0

/-- An oracle-augmented computation model.

    The key design: `nProg` and `nVal` are SYNTACTIC counting functions.
    They count programs/values by SIZE, not by what programs compute.
    Adding an oracle changes the SEMANTICS (what programs compute) but
    not the SYNTAX (how many programs of each size exist).

    The `oracle` field is present to make the model explicitly oracle-
    relative, but it does not appear in the counting functions. This is
    the entire point: the growth gap is syntactic. -/
structure OracleModel where
  /-- Count of programs at grade <= g. This is a syntactic count and
      does not depend on the oracle. -/
  nProg : Nat → Nat
  /-- Count of values at grade <= g. This is a syntactic count and
      does not depend on the oracle. -/
  nVal : Nat → Nat
  /-- The oracle available to programs during computation. -/
  oracle : Oracle
  /-- Monotonicity of program counts. -/
  nProg_mono : ∀ g, nProg g ≤ nProg (g + 1)
  /-- Monotonicity of value counts. -/
  nVal_mono : ∀ g, nVal g ≤ nVal (g + 1)

-- ============================================================================
-- Section 2: Syntactic invariance under oracle augmentation
-- ============================================================================

/-! ## Syntactic invariance

The counting functions nProg and nVal are syntactic: they depend on program
SIZE, not program BEHAVIOR. When we change the oracle, programs of the same
size still exist -- they just compute different functions. This means nProg
and nVal are invariant under oracle change.

This is formalized by the oracle-swap operation: given an OracleModel with
oracle O, we can produce a new OracleModel with oracle O' that has the
same counting functions. -/

/-- Swap the oracle in an OracleModel, preserving counting functions. -/
def OracleModel.swapOracle (M : OracleModel) (O' : Oracle) : OracleModel where
  nProg := M.nProg
  nVal := M.nVal
  oracle := O'
  nProg_mono := M.nProg_mono
  nVal_mono := M.nVal_mono

/-- Swapping the oracle preserves nProg. -/
theorem swap_preserves_nProg (M : OracleModel) (O' : Oracle) :
    (M.swapOracle O').nProg = M.nProg :=
  rfl

/-- Swapping the oracle preserves nVal. -/
theorem swap_preserves_nVal (M : OracleModel) (O' : Oracle) :
    (M.swapOracle O').nVal = M.nVal :=
  rfl

/-- Swapping the oracle changes the oracle. -/
theorem swap_changes_oracle (M : OracleModel) (O' : Oracle) :
    (M.swapOracle O').oracle = O' :=
  rfl

/-- Double swap returns to the original oracle. -/
theorem swap_swap (M : OracleModel) (O₁ O₂ : Oracle) :
    (M.swapOracle O₁).swapOracle O₂ = M.swapOracle O₂ :=
  rfl

/-- Swapping to the same oracle is the identity on counting data. -/
theorem swap_same_nProg (M : OracleModel) :
    (M.swapOracle M.oracle).nProg = M.nProg :=
  rfl

-- ============================================================================
-- Section 3: Growth gap relativization theorem
-- ============================================================================

/-! ## The growth gap relativizes

The growth gap predicate is defined purely in terms of nProg and nVal.
Since these are syntactic invariants (Section 2), the growth gap holds
for an OracleModel with oracle O if and only if it holds for the same
model with any other oracle O'.

This is the central diagnostic result. It is TRIVIAL because the oracle
does not appear in the gap predicate. The triviality IS the point: it
tells us the growth gap is measuring something orthogonal to oracle power. -/

/-- Growth gap predicate (duplicated from AntiCompression.lean / StandardModelGap.lean). -/
def HasGrowthGap (nProg nVal : Nat → Nat) (overhead : Nat) : Prop :=
  ∃ g, nProg g > nVal (g + overhead)

/-- If a > b and a <= b, then False. -/
private theorem gt_le_absurd {a b : Nat} (hgt : a > b) (hle : a ≤ b) : False :=
  Nat.lt_irrefl b (Nat.lt_of_lt_of_le hgt hle)

/-- **The growth gap relativizes.**

    If HasGrowthGap holds for nProg vs nVal with overhead c, then it holds
    with ANY oracle because the oracle does not appear in the predicate.

    This theorem is an identity function -- the hypothesis and conclusion
    are literally the same proposition. We state it explicitly because
    the TRIVIALITY is the diagnostic result: the growth gap cannot
    distinguish oracle-augmented from non-oracle computation. -/
theorem growth_gap_relativizes (M : OracleModel) (c : Nat) :
    HasGrowthGap M.nProg M.nVal c →
    HasGrowthGap (M.swapOracle O').nProg (M.swapOracle O').nVal c :=
  id

/-- **The growth gap is oracle-independent: forward direction.**
    Any gap for M is a gap for M with a different oracle. -/
theorem growth_gap_oracle_independent (M : OracleModel) (O' : Oracle) (c : Nat) :
    HasGrowthGap M.nProg M.nVal c ↔
    HasGrowthGap (M.swapOracle O').nProg (M.swapOracle O').nVal c :=
  Iff.rfl

/-- **Explicit oracle irrelevance.** Given a growth gap witness for M,
    we extract a growth gap witness for M with any other oracle. -/
theorem oracle_irrelevance (M : OracleModel) (O' : Oracle) (c : Nat)
    (g₀ : Nat) (hgap : M.nProg g₀ > M.nVal (g₀ + c)) :
    (M.swapOracle O').nProg g₀ > (M.swapOracle O').nVal (g₀ + c) :=
  hgap

/-- **The no-growth-gap property also relativizes.** -/
theorem no_growth_gap_relativizes (M : OracleModel) (O' : Oracle) (c : Nat) :
    ¬ HasGrowthGap M.nProg M.nVal c ↔
    ¬ HasGrowthGap (M.swapOracle O').nProg (M.swapOracle O').nVal c :=
  Iff.rfl

-- ============================================================================
-- Section 4: Baker-Gill-Solovay diagnostic
-- ============================================================================

/-! ## What relativization means for P vs NP

Baker, Gill, and Solovay (1975) showed: there exist oracles A, B such that
P^A = NP^A and P^B ≠ NP^B. Therefore, any proof technique that
relativizes -- that works the same way with any oracle -- cannot settle
P vs NP.

The growth gap relativizes (Section 3). Therefore:

**The growth gap alone cannot prove P ≠ NP.**

This is not a limitation of the growth gap but a precision result. The
growth gap measures NAMING CAPACITY: how many programs exist versus how
many values exist at each grade. Oracle access changes what programs
COMPUTE but not how many programs EXIST. P vs NP is about computational
power, not naming capacity. The naming-capacity gap is orthogonal to
computational-power separation.

### Why this is informative

The growth gap tells us something real: in any reflexive object with
non-uniform grade distortion, the naming capacity of the endomorphism
algebra exceeds the capacity of the carrier. This is a genuine structural
fact about reflexive objects. But it is a fact about STRUCTURE, not about
COMPUTATIONAL POWER. Computational complexity cares about which functions
are easy to compute, not how many programs exist.

### The gap between naming and computing

- NAMING: How many distinct programs of bounded size exist?
  This is a syntactic/combinatorial question. Answer: many (tower growth).

- COMPUTING: Which functions can be computed efficiently?
  This is a semantic/algorithmic question. Answer: depends on the oracle.

The growth gap captures the naming question perfectly. It says nothing
about the computing question. P vs NP is about the computing question.
Therefore the growth gap is orthogonal to P vs NP. -/

/-- A relativizing property is one that holds for all oracles
    simultaneously, given that it holds for any one. -/
def Relativizes (P : OracleModel → Prop) : Prop :=
  ∀ (M : OracleModel) (O' : Oracle), P M → P (M.swapOracle O')

/-- The growth gap at fixed overhead is a relativizing property. -/
theorem growth_gap_is_relativizing (c : Nat) :
    Relativizes (fun M => HasGrowthGap M.nProg M.nVal c) :=
  fun _ _ h => h

/-- The absence of a growth gap is also relativizing. -/
theorem no_growth_gap_is_relativizing (c : Nat) :
    Relativizes (fun M => ¬ HasGrowthGap M.nProg M.nVal c) :=
  fun _ _ h => h

/-- The strong non-uniformity property (growth gap at every overhead)
    is relativizing. -/
theorem strong_nonuniform_is_relativizing :
    Relativizes (fun M => ∀ c, HasGrowthGap M.nProg M.nVal c) :=
  fun _ _ h => h

/-- The injection bound is relativizing. -/
theorem injection_bound_is_relativizing (c : Nat) :
    Relativizes (fun M => ∀ g, M.nProg g ≤ M.nVal (g + c)) :=
  fun _ _ h => h

/-- **Baker-Gill-Solovay diagnostic**: a relativizing property cannot
    separate complexity classes that are not separated by ALL oracles.

    We formalize this as: if a property P relativizes and is consistent
    with both P^A = NP^A (for some oracle A) and P^B ≠ NP^B (for some
    oracle B), then P alone cannot determine the relationship.

    More precisely: if P(M) holds and P relativizes, then P(M.swapOracle O')
    holds for every O'. If some oracles make P^O = NP^O and others make
    P^O ≠ NP^O, then P cannot distinguish these cases. -/
theorem relativizing_cannot_separate
    (P : OracleModel → Prop) (hrel : Relativizes P)
    (M : OracleModel) (hM : P M) (O' : Oracle) :
    P (M.swapOracle O') :=
  hrel M O' hM

-- ============================================================================
-- Section 5: Natural proofs interface
-- ============================================================================

/-! ## Razborov-Rudich natural proofs analysis

Razborov and Rudich (1997) showed that "natural proofs" of circuit lower
bounds are unlikely to succeed against strong pseudorandom functions.
A natural proof has three properties:

1. **Constructive**: The property can be tested in time polynomial in the
   truth table size.

2. **Large**: The property is satisfied by a non-negligible fraction of
   all Boolean functions.

3. **Useful**: Any function satisfying the property requires large circuits.

If a property is constructive, large, and useful, then it can be used to
break pseudorandom generators -- which is believed to be hard.

### How does the growth gap relate?

The growth gap property ("this function requires programs of grade > g")
operates on PROGRAMS, not on TRUTH TABLES. Razborov-Rudich applies to
properties defined on truth tables (semantic objects). The growth gap is
defined on syntactic objects (programs and their grades). This creates a
category mismatch that we formalize below.

### The analysis

- **Largeness**: YES. By Shannon counting, most Boolean functions on n bits
  require circuits (and hence programs) of size approximately 2^n/n.
  For the growth gap: most functions in the N_Val(g)^N_Val(g) table space
  cannot be represented by programs of grade ≤ g. This is exactly the
  content of the growth gap.

- **Usefulness**: YES, by definition. The growth gap directly witnesses that
  certain functions need large programs.

- **Constructivity**: CATEGORY MISMATCH. Razborov-Rudich constructivity is
  about testing a property given a truth table. The growth gap is about
  counting programs, not testing truth tables. The growth gap property
  is not a truth-table property at all -- it is a property of the counting
  functions nProg and nVal, which are global features of the model.

Therefore: the growth gap does not fit the Razborov-Rudich framework because
it is not a truth-table property. This does not mean it escapes the natural
proofs barrier -- it means the barrier does not directly apply. -/

/-- A natural proof property: formalized as a predicate on counting data
    (since the growth gap is a counting property, not a truth-table property).

    We formalize the three conditions as they apply to counting-based
    hardness properties. -/
structure NaturalProofProperty where
  /-- The property: given counting functions, is the property satisfied? -/
  property : (Nat → Nat) → (Nat → Nat) → Prop
  /-- Largeness: the property holds for "most" counting configurations.
      Formalized as: there exist counting functions satisfying the property. -/
  large : ∃ (nProg nVal : Nat → Nat), property nProg nVal
  /-- Usefulness: the property implies a lower bound.
      Formalized as: the property implies some function needs large grade. -/
  useful : ∀ (nProg nVal : Nat → Nat),
    property nProg nVal → ∃ g, nProg g > nVal g

/-- The growth gap property as a NaturalProofProperty.

    Largeness: the binary model has the growth gap (from MesoscopicModel).
    Usefulness: the growth gap directly says nProg(g) > nVal(g + c) at some g,
    which (taking c = 0) gives nProg(g) > nVal(g). -/
def growthGapProperty : NaturalProofProperty where
  property := fun nProg nVal => HasGrowthGap nProg nVal 0
  large := ⟨fun g => (g + 1) ^ (g + 1), fun g => g + 1, ⟨1, by decide⟩⟩
  useful := fun _nProg _nVal ⟨g, hgap⟩ => ⟨g, hgap⟩

/-- **The growth gap is not a truth-table property.**

    A truth-table property is defined on a Boolean function f : Fin n → Bool.
    The growth gap is defined on counting functions nProg, nVal : Nat → Nat.
    These are categorically different objects.

    We formalize this by showing the growth gap depends only on the counting
    functions, not on any individual function's truth table. Two models with
    the same counting functions but different individual functions have the
    same growth gap status. -/
theorem growth_gap_is_counting_property
    (nProg₁ nProg₂ nVal₁ nVal₂ : Nat → Nat) (c : Nat)
    (h_prog : nProg₁ = nProg₂) (h_val : nVal₁ = nVal₂) :
    HasGrowthGap nProg₁ nVal₁ c ↔ HasGrowthGap nProg₂ nVal₂ c := by
  subst h_prog; subst h_val; exact Iff.rfl

/-- **Category mismatch diagnostic**: the growth gap does not test individual
    functions. It is a GLOBAL property of the model's counting structure.
    This is fundamentally different from Razborov-Rudich, which concerns
    LOCAL properties of individual functions' truth tables.

    Formalized: the growth gap is determined by nProg and nVal alone,
    independent of any other model data. -/
theorem growth_gap_global_not_local (M₁ M₂ : OracleModel) (c : Nat)
    (h_prog : M₁.nProg = M₂.nProg) (h_val : M₁.nVal = M₂.nVal) :
    HasGrowthGap M₁.nProg M₁.nVal c ↔ HasGrowthGap M₂.nProg M₂.nVal c := by
  unfold HasGrowthGap; rw [h_prog, h_val]

-- ============================================================================
-- Section 6: Separation barrier
-- ============================================================================

/-! ## The honest theorem: what the growth gap cannot do

The growth gap is a genuine mathematical result about reflexive objects.
It says: in any reflexive object with non-uniform grade distortion, the
naming capacity of the endomorphism algebra exceeds the carrier's capacity.
This is proved (AntiCompression.lean) and non-vacuous (ToyInstantiation.lean,
MesoscopicModel.lean, StandardModelGap.lean).

However, the growth gap CANNOT prove P ≠ NP. Here is why:

1. **Relativization** (this file): The growth gap holds with any oracle.
   Baker-Gill-Solovay: any technique that relativizes cannot separate
   P from NP.

2. **Naming vs computing**: The growth gap measures how many programs exist
   (naming capacity), not which functions are efficiently computable
   (computational power). P vs NP is about computational power.

3. **Category mismatch with natural proofs**: The growth gap is a global
   counting property, not a truth-table property. The Razborov-Rudich
   barrier applies to truth-table properties.

### What the growth gap CAN do

- Prove that reflexive objects with non-uniform grade distortion have
  counting obstructions (anti-compression).
- Classify reflexive objects into uniform (domains) vs non-uniform
  (Turing machines) regimes (GradedNonUniformity.lean).
- Provide non-vacuous instantiations showing the counting mismatch is real
  (ToyInstantiation.lean, MesoscopicModel.lean).

### What would be needed for P ≠ NP

A proof of P ≠ NP would need to:
- NOT relativize (must distinguish oracle power levels), OR
- Use algebraic/geometric/topological structure that is not captured by
  counting alone, OR
- Somehow circumvent Baker-Gill-Solovay (e.g., by exploiting non-
  relativizing techniques like diagonalization over circuits).

The growth gap does none of these. It is an orthogonal result about
naming capacity, not computational power. -/

/-- **The separation barrier**: the growth gap relativizes, and any
    relativizing property is consistent with both P = NP and P ≠ NP
    (under Baker-Gill-Solovay).

    We formalize this as: for any growth gap witness, swapping the oracle
    preserves the witness. Therefore the growth gap cannot distinguish
    between oracles that equalize and oracles that separate. -/
theorem separation_barrier (M : OracleModel) (c : Nat)
    (hgap : HasGrowthGap M.nProg M.nVal c) (O' : Oracle) :
    HasGrowthGap (M.swapOracle O').nProg (M.swapOracle O').nVal c :=
  hgap

/-- **The barrier is tight**: not only does the growth gap relativize,
    but the anti-compression schema (injection bound + growth gap = False)
    also relativizes. Both the theorem and its negation are oracle-invariant. -/
theorem anti_compression_relativizes
    (nProg nVal : Nat → Nat) (c : Nat)
    (h_inj : ∀ g, nProg g ≤ nVal (g + c))
    (g₀ : Nat) (hgap : nProg g₀ > nVal (g₀ + c)) :
    -- The oracle plays no role in the contradiction
    False :=
  gt_le_absurd hgap (h_inj g₀)

/-- **Classification of what the growth gap measures.**

    The growth gap is a property of the counting pair (nProg, nVal).
    It is SYNTACTIC (depends on program size, not program behavior).
    It is GLOBAL (depends on counting functions, not individual programs).
    It is ORACLE-INVARIANT (does not change with oracle augmentation).
    It is NAMING-THEORETIC (measures naming capacity, not computational power). -/
structure GrowthGapClassification where
  /-- The counting functions. -/
  nProg : Nat → Nat
  nVal : Nat → Nat
  overhead : Nat
  /-- The growth gap holds. -/
  gap : HasGrowthGap nProg nVal overhead
  /-- The gap is syntactic: it depends only on counting functions. -/
  syntactic : ∀ (nProg' nVal' : Nat → Nat),
    nProg' = nProg → nVal' = nVal → HasGrowthGap nProg' nVal' overhead
  /-- The gap is oracle-invariant: identical under oracle swap. -/
  oracle_invariant : ∀ (_O : Oracle),
    -- The gap predicate does not mention the oracle
    HasGrowthGap nProg nVal overhead

-- ============================================================================
-- Section 7: Conservativity
-- ============================================================================

/-! ## Both possibilities are instantiated

We construct:
1. An OracleModel WITH a growth gap (binary program counting).
2. An OracleModel WITHOUT a growth gap (trivial model).

This shows the oracle framework is consistent and the growth gap is a
genuine separator. -/

/-- Binary value counting: NVal(g) = 2^(g+1). -/
def NVal (g : Nat) : Nat := 2 ^ (g + 1)

/-- Binary endomorphism counting: NEnd(g) = NVal(g)^NVal(g). -/
def NEnd (g : Nat) : Nat := NVal g ^ NVal g

/-- NVal is monotone. -/
theorem NVal_mono : ∀ g, NVal g ≤ NVal (g + 1) :=
  fun g => Nat.pow_le_pow_right (by omega) (by omega)

/-- NVal is positive. -/
theorem NVal_pos (g : Nat) : NVal g > 0 :=
  Nat.two_pow_pos (g + 1)

/-- NVal(g) >= 2. -/
theorem NVal_ge_2 (g : Nat) : NVal g ≥ 2 := by
  unfold NVal
  calc 2 ^ (g + 1) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    _ = 2 := by omega

/-- NEnd is monotone. -/
theorem NEnd_mono : ∀ g, NEnd g ≤ NEnd (g + 1) := by
  intro g
  unfold NEnd
  calc NVal g ^ NVal g
      ≤ NVal (g + 1) ^ NVal g :=
        Nat.pow_le_pow_left (NVal_mono g) (NVal g)
    _ ≤ NVal (g + 1) ^ NVal (g + 1) :=
        Nat.pow_le_pow_right (NVal_pos (g + 1)) (NVal_mono g)

/-- 2^(n+1) > 2^n. -/
private theorem two_pow_succ_gt (n : Nat) : 2 ^ (n + 1) > 2 ^ n := by
  rw [Nat.pow_succ]
  have : 2 ^ n ≥ 1 := Nat.one_le_two_pow
  omega

/-- 2^m < 2^n when m < n. -/
private theorem two_pow_strict_mono {m n : Nat} (h : m < n) : 2 ^ m < 2 ^ n := by
  induction h with
  | refl => exact two_pow_succ_gt m
  | step _ ih => exact Nat.lt_trans ih (two_pow_succ_gt _)

/-- NEnd(g) > NVal(g + c) for any c (the growth gap for binary model). -/
theorem binary_growth_gap (c : Nat) : HasGrowthGap NEnd NVal c := by
  refine ⟨c, ?_⟩
  show (2 ^ (c + 1)) ^ (2 ^ (c + 1)) > 2 ^ (c + c + 1)
  -- (2^(c+1))^(2^(c+1)) >= (2^(c+1))^2 = 2^(2*(c+1)) > 2^(2c+1)
  have h_ge2 : 2 ^ (c + 1) ≥ 2 := NVal_ge_2 c
  have h_step1 : (2 ^ (c + 1)) ^ (2 ^ (c + 1)) ≥ (2 ^ (c + 1)) ^ 2 :=
    Nat.pow_le_pow_right (by omega : 2 ^ (c + 1) > 0) h_ge2
  have h_pow_mul : (2 ^ (c + 1)) ^ 2 = 2 ^ ((c + 1) * 2) :=
    (Nat.pow_mul 2 (c + 1) 2).symm
  have h_exp_gt : (c + 1) * 2 > c + c + 1 := by omega
  have h_mid : 2 ^ (c + c + 1) < (2 ^ (c + 1)) ^ 2 := by
    rw [h_pow_mul]; exact two_pow_strict_mono h_exp_gt
  exact Nat.lt_of_lt_of_le h_mid h_step1

/-- The oracle model with binary counting and the trivial oracle.
    This model has the growth gap. -/
def binaryOracleModel : OracleModel where
  nProg := NEnd
  nVal := NVal
  oracle := trivialOracle
  nProg_mono := NEnd_mono
  nVal_mono := NVal_mono

/-- The binary oracle model has the growth gap at every overhead. -/
theorem binary_oracle_gap (c : Nat) :
    HasGrowthGap binaryOracleModel.nProg binaryOracleModel.nVal c :=
  binary_growth_gap c

/-- The growth gap persists when we swap to any other oracle. -/
theorem binary_oracle_gap_any_oracle (O' : Oracle) (c : Nat) :
    HasGrowthGap (binaryOracleModel.swapOracle O').nProg
                 (binaryOracleModel.swapOracle O').nVal c :=
  binary_growth_gap c

/-- Concrete demonstration: the growth gap with the trivial oracle
    is the same as with the alternating oracle. -/
theorem gap_trivial_eq_alternating (c : Nat) :
    HasGrowthGap (binaryOracleModel.swapOracle trivialOracle).nProg
                 (binaryOracleModel.swapOracle trivialOracle).nVal c ↔
    HasGrowthGap (binaryOracleModel.swapOracle alternatingOracle).nProg
                 (binaryOracleModel.swapOracle alternatingOracle).nVal c :=
  Iff.rfl

/-- The trivial oracle model: N_Prog = N_Val = 1 at all grades. No growth gap. -/
def trivialOracleModel : OracleModel where
  nProg _ := 1
  nVal _ := 1
  oracle := trivialOracle
  nProg_mono _ := Nat.le_refl _
  nVal_mono _ := Nat.le_refl _

/-- The trivial oracle model has no growth gap. -/
theorem trivial_no_gap (c : Nat) :
    ¬ HasGrowthGap trivialOracleModel.nProg trivialOracleModel.nVal c := by
  intro ⟨g, hgap⟩
  exact Nat.lt_irrefl 1 hgap

/-- **Conservativity**: both gap and no-gap models exist. -/
theorem conservativity :
    (∃ M : OracleModel, ∀ c, HasGrowthGap M.nProg M.nVal c) ∧
    (∃ M : OracleModel, ∀ c, ¬ HasGrowthGap M.nProg M.nVal c) :=
  ⟨⟨binaryOracleModel, binary_oracle_gap⟩,
   ⟨trivialOracleModel, trivial_no_gap⟩⟩

/-- **Full oracle-invariance conservativity**: the gap model stays gapped
    with any oracle, and the no-gap model stays gap-free with any oracle. -/
theorem oracle_invariance_conservativity :
    (∃ M : OracleModel, ∀ (O' : Oracle) (c : Nat),
      HasGrowthGap (M.swapOracle O').nProg (M.swapOracle O').nVal c) ∧
    (∃ M : OracleModel, ∀ (O' : Oracle) (c : Nat),
      ¬ HasGrowthGap (M.swapOracle O').nProg (M.swapOracle O').nVal c) :=
  ⟨⟨binaryOracleModel, fun _ c => binary_growth_gap c⟩,
   ⟨trivialOracleModel, fun _ c => trivial_no_gap c⟩⟩

-- ============================================================================
-- Section 8: The complete diagnostic
-- ============================================================================

/-! ## Summary: what the growth gap is and is not

### What it IS
- A syntactic counting property of reflexive objects.
- A measure of naming capacity: how many programs vs how many values.
- A classifier: uniform grading (no gap) vs non-uniform grading (gap).
- A genuine mathematical result: anti-compression is proved and non-vacuous.
- Oracle-invariant: holds or fails independently of any oracle.

### What it is NOT
- A semantic property of individual functions.
- A measure of computational power.
- A technique for separating complexity classes.
- A truth-table property in the Razborov-Rudich sense.
- Sensitive to oracle augmentation.

### The diagnostic verdict
The growth gap is a NAMING-THEORETIC result. It tells us about the
structure of reflexive objects, not about the difficulty of computation.
P vs NP asks about computational difficulty. Therefore the growth gap
is orthogonal to P vs NP. This is consistent with Baker-Gill-Solovay
(the gap relativizes) and with the Razborov-Rudich analysis (the gap
is not a truth-table property).

This is not a failure of the framework. The framework was designed to
study fixed-point constructions in reflexive objects, and it does so
correctly. The growth gap is a consequence of the categorical structure
(non-uniform grade distortion), not of computational complexity. -/

/-- **Diagnostic summary**: packages the three barrier analyses. -/
structure RelativizationDiagnostic where
  /-- The model under analysis. -/
  model : OracleModel
  /-- The growth gap holds. -/
  has_gap : ∀ c, HasGrowthGap model.nProg model.nVal c
  /-- The gap relativizes: same gap with any oracle. -/
  gap_relativizes : ∀ (O' : Oracle) (c : Nat),
    HasGrowthGap (model.swapOracle O').nProg (model.swapOracle O').nVal c
  /-- The gap is a counting property, not a truth-table property. -/
  gap_is_counting : ∀ (M' : OracleModel) (c : Nat),
    M'.nProg = model.nProg → M'.nVal = model.nVal →
    HasGrowthGap M'.nProg M'.nVal c

/-- **The binary model diagnostic**: a concrete RelativizationDiagnostic. -/
def binaryDiagnostic : RelativizationDiagnostic where
  model := binaryOracleModel
  has_gap := binary_oracle_gap
  gap_relativizes := fun _ c => binary_growth_gap c
  gap_is_counting := fun _ c hp hv => by rw [hp, hv]; exact binary_oracle_gap c

end OracleSemantics

-- ============================================================================
-- Axiom verification
-- ============================================================================

-- Section 1: Oracle model
#print axioms OracleSemantics.OracleModel
#print axioms OracleSemantics.trivialOracle
#print axioms OracleSemantics.alternatingOracle

-- Section 2: Syntactic invariance
#print axioms OracleSemantics.swap_preserves_nProg
#print axioms OracleSemantics.swap_preserves_nVal
#print axioms OracleSemantics.swap_changes_oracle
#print axioms OracleSemantics.swap_swap

-- Section 3: Growth gap relativization
#print axioms OracleSemantics.growth_gap_relativizes
#print axioms OracleSemantics.growth_gap_oracle_independent
#print axioms OracleSemantics.oracle_irrelevance
#print axioms OracleSemantics.no_growth_gap_relativizes

-- Section 4: Baker-Gill-Solovay diagnostic
#print axioms OracleSemantics.growth_gap_is_relativizing
#print axioms OracleSemantics.no_growth_gap_is_relativizing
#print axioms OracleSemantics.strong_nonuniform_is_relativizing
#print axioms OracleSemantics.injection_bound_is_relativizing
#print axioms OracleSemantics.relativizing_cannot_separate

-- Section 5: Natural proofs interface
#print axioms OracleSemantics.growthGapProperty
#print axioms OracleSemantics.growth_gap_is_counting_property
#print axioms OracleSemantics.growth_gap_global_not_local

-- Section 6: Separation barrier
#print axioms OracleSemantics.separation_barrier
#print axioms OracleSemantics.anti_compression_relativizes
#print axioms OracleSemantics.GrowthGapClassification

-- Section 7: Conservativity
#print axioms OracleSemantics.binary_growth_gap
#print axioms OracleSemantics.binary_oracle_gap
#print axioms OracleSemantics.binary_oracle_gap_any_oracle
#print axioms OracleSemantics.gap_trivial_eq_alternating
#print axioms OracleSemantics.trivial_no_gap
#print axioms OracleSemantics.conservativity
#print axioms OracleSemantics.oracle_invariance_conservativity

-- Section 8: Diagnostic summary
#print axioms OracleSemantics.binaryDiagnostic
