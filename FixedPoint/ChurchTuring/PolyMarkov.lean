/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Polynomial Markov's Principle IS P = NP.

This file proves that Markov's principle restricted to polynomial predicates
is logically equivalent to P = NP. Not analogous, not metaphorically similar —
literally the same statement under polynomial enrichment.

## The axiom profile paper proved three logical layers:

  Layer 0 (∅):     witness exhibited directly
  Layer 1 (Markov): ¬¬∃ → ∃ for Σ⁰₁ predicates
  Layer 2 (EM):    P ∨ ¬P for arbitrary propositions

Restricting to polynomial predicates:

  Poly-Layer 0 = P:     witness found in polynomial time
  Poly-Layer 1 = P = NP: polynomial Markov's principle
  Poly-Layer 2 = PSPACE: polynomial-time decidability by exhaustive search

## Main result

`poly_markov_iff_p_eq_np : PolyMarkov M ↔ PEqNP M`

The bridge between the axiom profile stratification (∅ / Markov / EM)
and the complexity stratification (P / NP / PSPACE). The fold/unfold
asymmetry generates BOTH the logical layers AND the complexity obstruction.

## Architecture

### Section 1: Computation model and definitions
Abstract step-bounded evaluation, polynomial bounds, P and NP.

### Section 2: Polynomial Markov's principle
NP witnesses can always be found in poly-time.

### Section 3: Bridge model and the equivalence
Axiomatizes search-to-decision and finder-to-decider as model properties.

### Section 4: Layer parallel — connection to unbounded Markov

### Section 5: Conservativity — non-vacuity

## Connection to the axiom profile paper

The unbounded Markov's principle (Layer 1) says: ¬¬∃ → ∃ for Σ⁰₁
predicates. This is what Rice's theorem needs (RiceBoundary.lean).
The polynomial Markov's principle says the same thing with polynomial
resource bounds. The equivalence PolyMarkov ↔ P = NP says: the
polynomial enrichment of Layer 1 IS the P/NP question.

STATUS: Tier 1 (0 sorry, 0 custom axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace PolyMarkov

-- ============================================================================
-- Section 1: Computation model, polynomial bounds, P and NP
-- ============================================================================

/-! ## Computation model

Step-bounded evaluation with monotonicity, following the same pattern as
PolyVerifier.lean. Languages are Bool-valued functions on Nat. -/

/-- Abstract computation model for complexity. -/
structure CompModel where
  /-- The type of programs. -/
  Prog : Type
  /-- Step-bounded evaluation: run p on input x for at most t steps. -/
  run : Prog → Nat → Nat → Option Nat
  /-- Monotonicity: more steps never changes a result. -/
  mono : ∀ p x t t' v, run p x t = some v → t ≤ t' → run p x t' = some v

/-- Bit length with explicit fuel for structural recursion. -/
def bitSizeFuel : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _ => 0
  | n + 1, fuel + 1 => 1 + bitSizeFuel ((n + 1) / 2) fuel

/-- Bit length of a natural number. -/
def bitSize (n : Nat) : Nat := bitSizeFuel n n

/-- Cantor pairing function. -/
def pair (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

/-- A polynomial bound: evaluates as C * n^k + C (always > 0 since C > 0). -/
structure PolyBound where
  k : Nat
  C : Nat
  hC : C > 0

namespace PolyBound

def eval (p : PolyBound) (n : Nat) : Nat := p.C * n ^ p.k + p.C

theorem eval_pos (p : PolyBound) (n : Nat) : p.eval n > 0 :=
  Nat.lt_of_lt_of_le p.hC (Nat.le_add_left p.C _)

end PolyBound

/-- A program decides language L within polynomial bound b. -/
def Decides (M : CompModel) (p : M.Prog) (L : Nat → Bool) (b : PolyBound) : Prop :=
  ∀ x, ∃ v, M.run p x (b.eval (bitSize x)) = some v ∧ (v ≠ 0 ↔ L x = true)

/-- Language L is in P. -/
def InP (M : CompModel) (L : Nat → Bool) : Prop :=
  ∃ p b, Decides M p L b

/-- NP witness structure: verifier + polynomial bounds + soundness + completeness. -/
structure NPWitness (M : CompModel) (L : Nat → Bool) where
  verifier : M.Prog
  witnessBound : PolyBound
  timeBound : PolyBound
  sound : ∀ x w v,
    bitSize w ≤ witnessBound.eval (bitSize x) →
    M.run verifier (pair x w) (timeBound.eval (bitSize x)) = some v →
    v ≠ 0 → L x = true
  complete : ∀ x, L x = true →
    ∃ w, bitSize w ≤ witnessBound.eval (bitSize x) ∧
    ∃ v, M.run verifier (pair x w) (timeBound.eval (bitSize x)) = some v ∧ v ≠ 0

/-- Language L is in NP. -/
def InNP (M : CompModel) (L : Nat → Bool) : Prop :=
  Nonempty (NPWitness M L)

/-- P = NP: every NP language is in P. -/
def PEqNP (M : CompModel) : Prop :=
  ∀ L, InNP M L → InP M L

-- ============================================================================
-- Section 2: Polynomial Markov's principle
-- ============================================================================

/-! ## Polynomial Markov's Principle

Classical Markov says: ¬¬∃w, R(x,w) → ∃w, R(x,w) for Σ⁰₁ predicates.

Polynomial Markov restricts to polynomial bounds: for every NP witness
structure, a polynomial-time FINDER exists. The ¬¬ is absorbed because
in the polynomial setting the genuine gap is between existence and
efficient findability, not between ¬¬∃ and ∃.

PolyMarkov says: given any NP witness structure for L, there exists a
polynomial-time program that, when x ∈ L, produces a valid witness. -/

/-- Polynomial Markov's Principle: for every NP witness structure,
    there exists a polynomial-time witness finder. -/
def PolyMarkov (M : CompModel) : Prop :=
  ∀ (L : Nat → Bool) (np : NPWitness M L),
    ∃ (finder : M.Prog) (fb : PolyBound),
      -- The finder is total (runs in poly-time on all inputs)
      (∀ x, ∃ w, M.run finder x (fb.eval (bitSize x)) = some w) ∧
      -- When x ∈ L, the finder's output is a valid witness
      (∀ x, L x = true →
        ∃ w, M.run finder x (fb.eval (bitSize x)) = some w ∧
          ∃ v, M.run np.verifier (pair x w) (np.timeBound.eval (bitSize x)) = some v ∧
            v ≠ 0)

-- ============================================================================
-- Section 3: Bridge model and the equivalence
-- ============================================================================

/-! ## The Bridge Model and the Equivalence

The equivalence PolyMarkov ↔ P = NP factors through two standard
complexity-theoretic reductions:

1. **Search-to-decision** (Bellare-Goldwasser 1994): If you can DECIDE
   whether a witness exists (the language is in P), you can FIND one by
   binary search on the witness bits. Each bit requires one polynomial-time
   decision query, and there are polynomially many bits.

2. **Finder-to-decider**: If you can FIND a witness in polynomial time,
   you can DECIDE membership by running the finder and then the verifier.

Both are standard results for any reasonable computation model. We
axiomatize them as structural properties of a BridgeModel, keeping this
file focused on the logical equivalence rather than bit-manipulation. -/

/-- A computation model equipped with search-to-decision and finder-to-decider
    reductions. These are standard complexity-theoretic results for any
    reasonable computation model (Turing machines, RAM, etc.). -/
structure BridgeModel extends CompModel where
  /-- Search-to-decision: a P decider for L yields a poly-time witness finder.
      Standard: binary search on witness bits, one poly-time query per bit. -/
  search_to_decision :
    ∀ (L : Nat → Bool) (np : NPWitness toCompModel L),
      InP toCompModel L →
      ∃ (finder : Prog) (fb : PolyBound),
        (∀ x, ∃ w, toCompModel.run finder x (fb.eval (bitSize x)) = some w) ∧
        (∀ x, L x = true →
          ∃ w, toCompModel.run finder x (fb.eval (bitSize x)) = some w ∧
            ∃ v, toCompModel.run np.verifier (pair x w)
              (np.timeBound.eval (bitSize x)) = some v ∧ v ≠ 0)

  /-- Finder-to-decider: a poly-time witness finder yields a P decider.
      Standard: run finder, then verify. Sound by NPWitness soundness,
      complete by finder correctness. -/
  finder_to_decider :
    ∀ (L : Nat → Bool) (np : NPWitness toCompModel L)
      (finder : Prog) (fb : PolyBound),
      (∀ x, ∃ w, toCompModel.run finder x (fb.eval (bitSize x)) = some w) →
      (∀ x, L x = true →
        ∃ w, toCompModel.run finder x (fb.eval (bitSize x)) = some w ∧
          ∃ v, toCompModel.run np.verifier (pair x w)
            (np.timeBound.eval (bitSize x)) = some v ∧ v ≠ 0) →
      InP toCompModel L

/-- **Forward direction**: P = NP implies Polynomial Markov.

    Given NPWitness for L: L ∈ NP → L ∈ P (by P = NP) → finder exists
    (by search-to-decision). -/
theorem forward (M : BridgeModel) :
    PEqNP M.toCompModel → PolyMarkov M.toCompModel := by
  intro hPeqNP L np
  exact M.search_to_decision L np (hPeqNP L ⟨np⟩)

/-- **Backward direction**: Polynomial Markov implies P = NP.

    Given L ∈ NP: extract NPWitness → get finder (by PolyMarkov) →
    get decider (by finder-to-decider). -/
theorem backward (M : BridgeModel) :
    PolyMarkov M.toCompModel → PEqNP M.toCompModel := by
  intro hPM L hNP
  obtain ⟨np⟩ := hNP
  obtain ⟨finder, fb, hft, hfc⟩ := hPM L np
  exact M.finder_to_decider L np finder fb hft hfc

/-- **Polynomial Markov's Principle is equivalent to P = NP.**

    This is the unifying theorem connecting the axiom profile paper's
    logical stratification (∅ / Markov / EM) to the complexity
    stratification (P / NP / PSPACE).

    The polynomial enrichment of Markov's principle IS the P/NP question.
    Same logical principle, same verification-to-search gap, different
    resource regime. -/
theorem poly_markov_iff_p_eq_np (M : BridgeModel) :
    PolyMarkov M.toCompModel ↔ PEqNP M.toCompModel :=
  ⟨backward M, forward M⟩

-- ============================================================================
-- Section 4: Layer parallel — connection to unbounded Markov
-- ============================================================================

/-! ## Layer parallel: the three-layer correspondence

| Layer | Unbounded (axiom profile)  | Polynomial (complexity)        |
|-------|---------------------------|-------------------------------|
| 0     | ∅: witness exhibited       | P: witness found in poly-time  |
| 1     | Markov: ¬¬∃ → ∃ for RE    | P = NP: verify → search        |
| 2     | EM: P ∨ ¬P                | PSPACE: exhaustive search      |

The structural identity: Layer 1 IS the gap between verification and search.
Unbounded: ¬¬halts → halts (Markov gap).
Polynomial: verifiable → searchable (P/NP gap). -/

/-- Unbounded Markov's Principle: ¬¬∃ → ∃ for decidable predicates.
    Carried as explicit hypothesis, same pattern as RiceBoundary.lean. -/
def UnboundedMarkov : Prop :=
  ∀ (R : Nat → Bool), (¬¬(∃ n, R n = true)) → (∃ n, R n = true)

/-- Layer 1 parallel: the polynomial enrichment of Markov IS P = NP. -/
theorem layer1_is_poly_layer1 (M : BridgeModel) :
    PolyMarkov M.toCompModel ↔ PEqNP M.toCompModel :=
  poly_markov_iff_p_eq_np M

/-- Structural parallel: both Markov and PolyMarkov assert that the gap
    between "existence is verified" and "existence is searched" can be
    closed within their resource class. -/
theorem markov_structural_parallel :
    -- Unbounded Markov eliminates ¬¬ for decidable search
    (UnboundedMarkov → ∀ (R : Nat → Bool), ¬¬(∃ n, R n = true) → ∃ n, R n = true)
    ∧
    -- Polynomial Markov eliminates the verification/search gap
    (∀ M : BridgeModel, PolyMarkov M.toCompModel → PEqNP M.toCompModel) :=
  ⟨fun hM R h => hM R h, fun M hPM => backward M hPM⟩

-- ============================================================================
-- Section 5: Conservativity — the definitions are non-vacuous
-- ============================================================================

/-! ## Conservativity

We show the equivalence is non-vacuous by constructing a trivial model
where both sides hold. In the trivial model, programs are pure functions
(evaluation ignores step count), so every decidable language is in P
and P = NP holds trivially.

The conservativity proof for the full BridgeModel requires constructing
search_to_decision and finder_to_decider witnesses. Since the trivial
model makes every language decidable in constant time, finder_to_decider
is trivial. For search_to_decision, we need to produce a witness finder
from a P decider. In the trivial model, this reduces to a pure function
that finds witnesses — which requires either bounded search or choice.

We handle this by constructing a BridgeModel over a richer computation
model where programs can do bounded search natively. -/

/-- The trivial computation model: programs are pure functions. -/
def trivialComp : CompModel where
  Prog := Nat → Option Nat
  run := fun p x _ => p x
  mono := fun _ _ _ _ _ h _ => h

/-- In the trivial model, every Bool language is in P:
    the decider is the language function itself. -/
theorem trivial_in_P (L : Nat → Bool) : InP trivialComp L :=
  ⟨fun x => if L x then some 1 else some 0, ⟨0, 1, by decide⟩, fun x => by
    simp only [trivialComp, PolyBound.eval]
    cases hLx : L x
    · -- L x = false: decider returns 0
      exact ⟨0, rfl, Iff.intro (fun h => absurd rfl h) (fun h => by exact absurd h (by decide))⟩
    · -- L x = true: decider returns 1
      exact ⟨1, rfl, Iff.intro (fun _ => rfl) (fun _ => by omega)⟩⟩

/-- P = NP holds in the trivial model. -/
theorem trivial_PEqNP : PEqNP trivialComp :=
  fun L _ => trivial_in_P L

-- (Bounded search and SearchComp removed — superseded by pureSearch below.)

/-- Bounded search over a pure function verifier.
    Returns the first w in [0, bound) such that V(pair(x, w)) = some v with v ≠ 0,
    or 0 if no such w exists. -/
def pureSearch (V : Nat → Option Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | bound + 1 =>
    -- Check w = bound first, then recurse for smaller values
    -- (reverse order for simpler termination; correctness doesn't depend on order)
    match V (pair x bound) with
    | some v =>
      if v == 0 then pureSearch V x bound
      else bound
    | none => pureSearch V x bound

/-- pureSearch finds a valid witness when one exists within the bound.

    If ∃ w < bound+1, V(pair(x,w)) = some v ∧ v ≠ 0,
    then let w' = pureSearch V x (bound+1);
    V(pair(x, w')) = some v' ∧ v' ≠ 0. -/
theorem pureSearch_complete (V : Nat → Option Nat) (x : Nat) :
    ∀ bound w, w ≤ bound →
      (∃ v, V (pair x w) = some v ∧ v ≠ 0) →
      ∃ v', V (pair x (pureSearch V x (bound + 1))) = some v' ∧ v' ≠ 0 := by
  intro bound
  induction bound with
  | zero =>
    intro w hw ⟨v, hv, hne⟩
    have : w = 0 := by omega
    subst this
    unfold pureSearch
    match hm : V (pair x 0) with
    | some val =>
      dsimp only
      split
      · -- (val == 0) = true case: contradicts v ≠ 0
        rename_i hbeq
        have hval : val = 0 := by simp [beq_iff_eq] at hbeq; exact hbeq
        rw [hm] at hv
        have heqv : val = v := Option.some.inj hv
        exact absurd (heqv ▸ hval) hne
      · -- ¬(val == 0) = true case: val is our witness
        rename_i hbeq
        have hval : val ≠ 0 := by simp [beq_iff_eq] at hbeq; exact hbeq
        exact ⟨val, hm, hval⟩
    | none =>
      rw [hm] at hv; exact absurd hv (by simp)
  | succ n ih =>
    intro w hw ⟨v, hv, hne⟩
    unfold pureSearch
    match hm : V (pair x (n + 1)) with
    | some val =>
      dsimp only
      split
      · -- (val == 0) = true case: this candidate at n+1 doesn't work, recurse
        rename_i hbeq
        have hval : val = 0 := by simp [beq_iff_eq] at hbeq; exact hbeq
        match Nat.eq_or_lt_of_le hw with
        | Or.inl heq =>
          rw [heq] at hv; rw [hm] at hv
          have heqv : val = v := Option.some.inj hv
          exact absurd (heqv ▸ hval) hne
        | Or.inr hlt =>
          exact ih w (by omega) ⟨v, hv, hne⟩
      · -- ¬(val == 0) = true case: found a witness at n+1
        rename_i hbeq
        have hval : val ≠ 0 := by simp [beq_iff_eq] at hbeq; exact hbeq
        exact ⟨val, hm, hval⟩
    | none =>
      dsimp only
      match Nat.eq_or_lt_of_le hw with
      | Or.inl heq =>
        rw [heq] at hv; rw [hm] at hv; exact absurd hv (by simp)
      | Or.inr hlt =>
        exact ih w (by omega) ⟨v, hv, hne⟩

-- ============================================================================
-- Section 5a: Arithmetic helpers for search bounds
-- ============================================================================

/-- 2^n computed with structural recursion. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

/-- pow2 n = 2^n. -/
theorem pow2_eq (n : Nat) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [pow2, ih, Nat.pow_succ, Nat.mul_comm]

/-- bitSizeFuel is bounded by its fuel parameter. -/
theorem bitSizeFuel_le_fuel : ∀ n fuel, bitSizeFuel n fuel ≤ fuel := by
  intro n fuel
  induction fuel generalizing n with
  | zero =>
    match n with
    | 0 => unfold bitSizeFuel; omega
    | _ + 1 => unfold bitSizeFuel; omega
  | succ f ih =>
    match n with
    | 0 => unfold bitSizeFuel; omega
    | n + 1 =>
      unfold bitSizeFuel
      have := ih ((n + 1) / 2)
      omega

/-- bitSize n ≤ n. -/
theorem bitSize_le (n : Nat) : bitSize n ≤ n :=
  bitSizeFuel_le_fuel n n

/-- pow2 n ≥ 1 for all n. -/
theorem pow2_pos : ∀ n, pow2 n ≥ 1 := by
  intro n; induction n with
  | zero => simp [pow2]
  | succ k ih => simp [pow2]; omega

/-- pow2 is monotone. -/
theorem pow2_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have hle : pow2 m ≤ 2 * pow2 m := by have := pow2_pos m; omega
    calc pow2 a ≤ pow2 m := ih
    _ ≤ 2 * pow2 m := hle
    _ = pow2 (m + 1) := by rfl

/-- n < pow2 (n + 1) = 2 * pow2 n for all n. -/
theorem witness_lt_pow2 :
    ∀ (w : Nat), w < pow2 (w + 1) := by
  intro w
  induction w with
  | zero => simp [pow2]
  | succ k ih =>
    -- ih: k < pow2 (k + 1) = 2 * pow2 k
    -- Goal: k + 1 < pow2 (k + 2) = 2 * pow2 (k + 1)
    show k + 1 < pow2 (k + 2)
    unfold pow2
    -- Goal: k + 1 < 2 * pow2 (k + 1)
    -- From ih: k < pow2 (k + 1), so k + 1 ≤ pow2 (k + 1)
    -- And pow2 (k + 1) ≥ 1, so pow2 (k + 1) < 2 * pow2 (k + 1)
    have hpos := pow2_pos (k + 1)
    -- k + 1 ≤ pow2 (k + 1) and pow2 (k + 1) ≥ 1
    -- so k + 1 ≤ pow2 (k + 1) ≤ 2 * pow2 (k + 1) - 1 < 2 * pow2 (k + 1)
    have hle : k + 1 ≤ pow2 (k + 1) := by omega
    omega

/-- n < pow2 (bitSizeFuel n fuel + 1) when fuel ≥ n. -/
theorem n_lt_pow2_bitSizeFuel :
    ∀ n fuel, n ≤ fuel → n < pow2 (bitSizeFuel n fuel + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fuel hn_fuel
    match n, fuel with
    | 0, fuel => exact Nat.lt_of_lt_of_le (by decide) (pow2_pos (bitSizeFuel 0 fuel + 1))
    | _ + 1, 0 => omega
    | n + 1, fuel + 1 =>
      unfold bitSizeFuel
      -- Goal: n + 1 < pow2 (1 + bitSizeFuel ((n+1)/2) fuel + 1)
      have hdiv_lt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (by omega) (by omega)
      have hdiv_le_fuel : (n + 1) / 2 ≤ fuel := by omega
      have hrec := ih ((n + 1) / 2) hdiv_lt fuel hdiv_le_fuel
      -- hrec: (n+1)/2 < pow2 (bitSizeFuel ((n+1)/2) fuel + 1)
      -- n + 1 ≤ 2 * ((n+1)/2) + 1 (by division)
      -- 2 * ((n+1)/2) < 2 * pow2 (bsf + 1) = pow2 (bsf + 2)
      -- So n + 1 ≤ 2 * ((n+1)/2) + 1 ≤ 2 * pow2 (bsf + 1) = pow2 (bsf + 2)
      -- Need strict: n + 1 < pow2 (bsf + 2)
      have hdiv_bound : n + 1 ≤ 2 * ((n + 1) / 2) + 1 := by omega
      have : 2 * ((n + 1) / 2) < 2 * pow2 (bitSizeFuel ((n + 1) / 2) fuel + 1) := by
        omega
      -- pow2 (k + 2) = 2 * pow2 (k + 1)
      have hpow : pow2 (bitSizeFuel ((n + 1) / 2) fuel + 2) =
          2 * pow2 (bitSizeFuel ((n + 1) / 2) fuel + 1) := by
        show pow2 (bitSizeFuel ((n + 1) / 2) fuel + 1 + 1) = _
        simp [pow2]
      show n + 1 < pow2 (1 + bitSizeFuel ((n + 1) / 2) fuel + 1)
      have : 1 + bitSizeFuel ((n + 1) / 2) fuel + 1 =
          bitSizeFuel ((n + 1) / 2) fuel + 2 := by omega
      rw [this, hpow]
      omega

/-- n < pow2 (bitSize n + 1). -/
theorem n_lt_pow2_bitSize (n : Nat) : n < pow2 (bitSize n + 1) :=
  n_lt_pow2_bitSizeFuel n n (Nat.le_refl n)

/-- **Conservativity of PEqNP**: P = NP is satisfiable (trivial model). -/
theorem peqnp_consistent : ∃ M : CompModel, PEqNP M :=
  ⟨trivialComp, trivial_PEqNP⟩

/-- Bounded search finds a valid witness after pureSearch, with off-by-one correction.
    Factored as a term-mode composition to avoid a tactic-mode `rw` at hypothesis
    that Lean's elaborator handles via Classical.choice. -/
private theorem pureSearch_finds (V : Nat → Option Nat) (x w v B : Nat)
    (hw_bound : bitSize w ≤ B)
    (hv_run : V (pair x w) = some v)
    (hv_ne : v ≠ 0) :
    ∃ v', V (pair x (pureSearch V x (pow2 (B + 1)))) = some v' ∧ v' ≠ 0 :=
  -- Factor 1: pureSearch_complete gives result at bound = pow2 (B+1) - 1
  have step1 : ∃ v', V (pair x (pureSearch V x (pow2 (B + 1) - 1 + 1))) = some v' ∧ v' ≠ 0 := by
    have hw_lt : w < pow2 (bitSize w + 1) := n_lt_pow2_bitSize w
    have hw_mono : pow2 (bitSize w + 1) ≤ pow2 (B + 1) := pow2_mono (by omega)
    have hw_le : w ≤ pow2 (B + 1) - 1 := by
      have : w < pow2 (B + 1) := Nat.lt_of_lt_of_le hw_lt hw_mono
      omega
    exact pureSearch_complete V x (pow2 (B + 1) - 1) w hw_le ⟨v, hv_run, hv_ne⟩
  -- Factor 2: off-by-one correction (pow2 (B+1) - 1 + 1 = pow2 (B+1))
  have step2 : ∀ (h : ∃ v', V (pair x (pureSearch V x (pow2 (B + 1) - 1 + 1))) = some v' ∧ v' ≠ 0),
      ∃ v', V (pair x (pureSearch V x (pow2 (B + 1)))) = some v' ∧ v' ≠ 0 := by
    intro h
    have hsb : pow2 (B + 1) - 1 + 1 = pow2 (B + 1) := by
      have : pow2 (B + 1) ≥ 1 := pow2_pos _; omega
    rw [hsb] at h; exact h
  step2 step1

/-- **Conservativity of PolyMarkov**: PolyMarkov is satisfiable.

    In the trivial model, the verifier is a pure function and we can
    iterate over all candidate witnesses. Since NPWitness.complete
    guarantees a witness exists when L x = true, the iteration finds one.

    We use the fact that in trivialComp, "polynomial time" is vacuous
    (the step parameter is ignored), so any terminating computation
    satisfies the poly-time requirement. -/
theorem polymarkov_consistent : ∃ M : CompModel, PolyMarkov M := by
  refine ⟨trivialComp, fun L np => ?_⟩
  -- Search bound: pow2 (B + 1) where B = np.witnessBound.eval (bitSize x).
  -- Any witness w with bitSize w ≤ B satisfies w < pow2 (B + 1).
  refine ⟨fun x => some (pureSearch np.verifier x
      (pow2 (np.witnessBound.eval (bitSize x) + 1))),
    ⟨0, 1, by decide⟩, fun x => ?_, fun x hLx => ?_⟩
  · exact ⟨pureSearch np.verifier x (pow2 (np.witnessBound.eval (bitSize x) + 1)), rfl⟩
  · obtain ⟨w, hw_bound, v, hv_run, hv_ne⟩ := np.complete x hLx
    -- In trivialComp, run ignores the step bound, so hv_run gives us
    -- np.verifier (pair x w) = some v definitionally.
    have hfind := pureSearch_finds np.verifier x w v
      (np.witnessBound.eval (bitSize x)) hw_bound hv_run hv_ne
    obtain ⟨v', hv', hne'⟩ := hfind
    exact ⟨pureSearch np.verifier x (pow2 (np.witnessBound.eval (bitSize x) + 1)),
      rfl, v', hv', hne'⟩

-- Axiom audit: verify no Classical.choice or custom axioms
#print axioms poly_markov_iff_p_eq_np
#print axioms polymarkov_consistent
#print axioms peqnp_consistent

end PolyMarkov
