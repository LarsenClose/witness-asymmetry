/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

AC0 Parity Diagnostic: can the anti-compression framework recover the
AC0/PARITY lower bound?

## The known result

Håstad (1987): PARITY on n bits requires AC0 circuits of size at least
2^{n^{1/(d-1)}} at depth d. In particular, no polynomial-size AC0 family
computes PARITY.

## What this file does

### Part 1: AC0 as a description scheme
AC0 circuits of bounded depth and size form a description scheme with
exponentially bounded counts (at most 2^(O(s log s)) circuits of size s).
We abstract this: any description scheme with desc_bound(s) ≤ 2^s.

### Part 2: Shannon gap for AC0
The anti-compression framework's counting machinery recovers the SHANNON
gap: most Boolean functions are not computable by polynomial-size AC0
circuits. But this is non-constructive — it doesn't name PARITY.

### Part 3: Sensitivity as structural content
We formalize average sensitivity of Boolean functions. PARITY has maximal
sensitivity (n), while polynomial-size AC0 circuits have polylogarithmic
sensitivity (Linial-Mansour-Nisan 1993 / Boppana 1997). We carry the
AC0 sensitivity bound as an explicit hypothesis (not an axiom keyword).

### Part 4: PARITY lower bound
Combining the sensitivity gap with the counting framework: PARITY requires
super-polynomial AC0 size. The proof factors as:
  (a) AC0-poly-size ⊂ low-sensitivity functions (structural hypothesis)
  (b) PARITY has maximal sensitivity (combinatorial fact)
  (c) Therefore PARITY ∉ AC0-poly-size

### Part 5: Diagnostic assessment
The framework PACKAGES the structural content (sensitivity bound) within
counting vocabulary but does NOT derive it. The anti-compression contribution
is the Shannon gap (generic). The PARITY-specific content comes entirely
from the sensitivity structure. Verdict: the framework re-packages known
structural facts in new vocabulary, contributing the counting envelope but
not the circuit-specific structural insights.

## Architecture connection

This file answers the diagnostic question from the spec: the anti-compression
framework's value for circuit complexity is in the GENERIC counting envelope
(Shannon gap), not in SPECIFIC lower bounds (which require structural input
like sensitivity, switching lemma, or approximation degree). The framework's
main value remains in the three-gap decomposition and ISP results, not in
circuit complexity.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace AC0Parity

-- ============================================================================
-- Section 1: Nat arithmetic helpers
-- ============================================================================

/-! ## Nat arithmetic helpers

Supporting lemmas for exponential comparisons and polynomial bounds. -/

/-- 2^n > n for all n. -/
theorem two_pow_gt_self : ∀ n : Nat, 2 ^ n > n
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_gt_self n
    rw [Nat.pow_succ]; omega

/-- 2^a < 2^b when a < b. -/
theorem two_pow_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases Nat.lt_succ_iff_lt_or_eq.mp h with
    | inl h' =>
      have := ih h'
      rw [Nat.pow_succ]
      have := Nat.one_le_two_pow (n := b)
      omega
    | inr h' =>
      subst h'
      rw [Nat.pow_succ]
      have := Nat.one_le_two_pow (n := a)
      omega

/-- 2^a ≤ 2^b when a ≤ b. -/
theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega : 0 < 2) h

/-- 2^n ≥ 1 for all n. -/
theorem two_pow_pos (n : Nat) : 2 ^ n ≥ 1 :=
  Nat.one_le_two_pow

-- ============================================================================
-- Section 2: Polynomial bounds and description schemes
-- ============================================================================

/-! ## Polynomial bounds and description schemes

A `PolyBound` represents a polynomial upper bound C * n^k + C. A
`DescriptionScheme` abstractly captures any system that maps a size bound
to a count of descriptions. -/

/-- Polynomial bound: evaluates to C * n^k + C. -/
structure PolyBound where
  k : Nat
  C : Nat

/-- Evaluate a polynomial bound at n. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat := p.C * n ^ p.k + p.C

/-- PolyBound.eval is monotone in n. -/
theorem PolyBound.eval_mono (p : PolyBound) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  unfold eval
  have : a ^ p.k ≤ b ^ p.k := Nat.pow_le_pow_left h p.k
  have : p.C * a ^ p.k ≤ p.C * b ^ p.k := Nat.mul_le_mul_left p.C ‹_›
  omega

/-- Abstract description scheme: maps size bound to count of descriptions. -/
structure DescriptionScheme where
  desc_bound : Nat → Nat
  desc_bound_mono : ∀ s, desc_bound s ≤ desc_bound (s + 1)

-- ============================================================================
-- Section 3: AC0 circuit model
-- ============================================================================

/-! ## AC0 circuit model

An AC0 circuit on n inputs has a fixed depth and size and computes a
Boolean function. An AC0 family provides one circuit per input length,
all sharing a constant depth bound. -/

/-- An AC0 circuit on n inputs: depth, size, and the function it computes. -/
structure AC0Circuit (n : Nat) where
  depth : Nat
  size : Nat
  eval : (Fin n → Bool) → Bool

/-- An AC0 family: one circuit per input length, constant depth. -/
structure AC0Family where
  depth : Nat
  circuits : ∀ n, AC0Circuit n
  depth_bound : ∀ n, (circuits n).depth ≤ depth

/-- Polynomial-size AC0: the family has polynomial size growth. -/
def PolySizeAC0 (fam : AC0Family) : Prop :=
  ∃ p : PolyBound, ∀ n, (fam.circuits n).size ≤ p.eval n

-- ============================================================================
-- Section 4: Parity
-- ============================================================================

/-! ## Parity function

PARITY on n bits: is the number of true bits odd?

We define parity by folding XOR across indices. The key property:
each input bit affects the output (maximal sensitivity). -/

/-- XOR (exclusive or) of two booleans. -/
def bxor (a b : Bool) : Bool :=
  match a, b with
  | false, b => b
  | true, b => !b

/-- bxor is commutative. -/
theorem bxor_comm (a b : Bool) : bxor a b = bxor b a := by
  cases a <;> cases b <;> rfl

/-- bxor is associative. -/
theorem bxor_assoc (a b c : Bool) : bxor (bxor a b) c = bxor a (bxor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- bxor with false is identity. -/
theorem bxor_false (a : Bool) : bxor a false = a := by
  cases a <;> rfl

/-- bxor with true is negation. -/
theorem bxor_true (a : Bool) : bxor a true = !a := by
  cases a <;> rfl

/-- Fold XOR over a range [0, m) applied to an input assignment. -/
def xorFold (x : Fin n → Bool) : Nat → Bool
  | 0 => false
  | m + 1 =>
    if h : m < n then
      bxor (xorFold x m) (x ⟨m, h⟩)
    else
      xorFold x m

/-- Parity on n bits: XOR of all input bits. -/
def parity (n : Nat) (x : Fin n → Bool) : Bool := xorFold x n

-- ============================================================================
-- Section 5: Sensitivity
-- ============================================================================

/-! ## Average sensitivity of Boolean functions

We define sensitivity at a single input (the number of coordinates
whose flip changes the output). -/

/-- Flip the i-th bit of an input assignment. -/
def flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !x i else x j

/-- flipBit agrees with x on all coordinates except i. -/
theorem flipBit_ne {n : Nat} (x : Fin n → Bool) (i j : Fin n) (hne : j ≠ i) :
    flipBit x i j = x j := by
  unfold flipBit; simp [hne]

/-- flipBit flips coordinate i. -/
theorem flipBit_eq {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    flipBit x i i = !x i := by
  unfold flipBit; simp

/-- flipBit is an involution. -/
theorem flipBit_flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  funext j
  unfold flipBit
  by_cases hji : j = i
  · subst hji; simp [Bool.not_not]
  · simp [hji]

/-- Sensitivity indicator: does flipping bit m change f(x)? Returns 1 if yes, 0 if no. -/
def sensIndicator {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (m : Nat) (h : m < n) : Nat :=
  if f x != f (flipBit x ⟨m, h⟩) then 1 else 0

/-- Point sensitivity: the number of coordinates whose flip changes f(x).
    Counted by folding over [0, m). -/
def pointSensitivityAux {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    if h : m < n then
      pointSensitivityAux f x m + sensIndicator f x m h
    else
      pointSensitivityAux f x m

/-- Point sensitivity of f at x. -/
def pointSensitivity {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : Nat :=
  pointSensitivityAux f x n

/-- sensIndicator is 0 or 1. -/
theorem sensIndicator_le_one {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (m : Nat) (h : m < n) :
    sensIndicator f x m h ≤ 1 := by
  unfold sensIndicator; split <;> omega

/-- pointSensitivityAux is bounded by m (for m ≤ n). -/
theorem pointSensitivityAux_le {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : ∀ m, m ≤ n → pointSensitivityAux f x m ≤ m := by
  intro m
  induction m with
  | zero => intro _; unfold pointSensitivityAux; omega
  | succ k ih =>
    intro hk
    unfold pointSensitivityAux
    by_cases hkn : k < n
    · simp [hkn]
      have h1 := ih (by omega)
      have h2 := sensIndicator_le_one f x k hkn
      omega
    · simp [hkn]
      have := ih (by omega)
      omega

/-- pointSensitivity is bounded by n. -/
theorem pointSensitivity_le {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : pointSensitivity f x ≤ n := by
  unfold pointSensitivity
  exact pointSensitivityAux_le f x n (Nat.le_refl n)

-- ============================================================================
-- Section 6: Parity has maximal sensitivity
-- ============================================================================

/-! ## Parity has maximal sensitivity

For PARITY, flipping any single bit flips the output (XOR is sensitive
to every coordinate). Therefore pointSensitivity(parity, x) = n for
all x. -/

/-- xorFold after flipping bit i: the fold disagrees exactly at step
    where i is processed. -/
theorem xorFold_flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n)
    (m : Nat) :
    xorFold (flipBit x i) m =
      if i.val < m then bxor (xorFold x m) true
      else xorFold x m := by
  induction m with
  | zero =>
    -- i.val < 0 is false, so result is xorFold x 0 = false
    have : ¬ (i.val < 0) := by omega
    simp [this]
    unfold xorFold; rfl
  | succ k ih =>
    unfold xorFold
    by_cases hkn : k < n
    · -- k < n: both branches unfold xorFold
      simp only [dite_true, hkn]
      rw [ih]
      by_cases hik : i.val < k
      · -- i < k: flip already happened, carry through
        have hik1 : i.val < k + 1 := by omega
        simp only [hik, ite_true, hik1]
        have hne : (⟨k, hkn⟩ : Fin n) ≠ i := by
          intro h; have := Fin.val_eq_of_eq h; simp at this; omega
        rw [flipBit_ne x i ⟨k, hkn⟩ hne]
        -- bxor (bxor (xorFold x k) true) (x k) = bxor (bxor (xorFold x k) (x k)) true
        cases xorFold x k <;> cases x ⟨k, hkn⟩ <;> rfl
      · by_cases hik_eq : i.val = k
        · -- i = k: flip happens now
          have hik1 : i.val < k + 1 := by omega
          simp only [hik, ite_false, hik1, ite_true]
          have heq : (⟨k, hkn⟩ : Fin n) = i := Fin.ext (by simp; omega)
          rw [heq, flipBit_eq]
          -- bxor (xorFold x k) (!x i) vs bxor (bxor (xorFold x k) (x i)) true
          cases xorFold x k <;> cases x i <;> rfl
        · -- i > k: flip hasn't happened yet
          have hnik : ¬ (i.val < k) := hik
          have hnik1 : ¬ (i.val < k + 1) := by omega
          simp only [hnik, ite_false, hnik1]
          have hne : (⟨k, hkn⟩ : Fin n) ≠ i := by
            intro h; have := Fin.val_eq_of_eq h; simp at this; omega
          rw [flipBit_ne x i ⟨k, hkn⟩ hne]
    · -- k ≥ n: xorFold doesn't unfold further
      simp only [dite_false, hkn]
      rw [ih]
      -- i.val < n ≤ k, so i.val < k, hence i.val < k + 1 iff i.val < k
      have hi_lt_k : i.val < k := by omega
      have hi_lt_k1 : i.val < k + 1 := by omega
      simp [hi_lt_k, hi_lt_k1]

/-- PARITY flips when any single bit is flipped. -/
theorem parity_flips {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    parity n (flipBit x i) = !parity n x := by
  unfold parity
  rw [xorFold_flipBit x i n]
  simp [i.isLt]
  rw [bxor_true]

/-- sensIndicator for parity is always 1 (every bit is influential). -/
theorem parity_sensIndicator {n : Nat} (x : Fin n → Bool)
    (m : Nat) (h : m < n) :
    sensIndicator (parity n) x m h = 1 := by
  unfold sensIndicator
  rw [parity_flips x ⟨m, h⟩]
  cases parity n x <;> rfl

/-- At every input, PARITY has sensitivity n: every bit is influential. -/
theorem parity_sensitivity_eq {n : Nat} (x : Fin n → Bool) :
    pointSensitivity (parity n) x = n := by
  unfold pointSensitivity
  suffices ∀ m, m ≤ n → pointSensitivityAux (parity n) x m = m from
    this n (Nat.le_refl n)
  intro m
  induction m with
  | zero => intro _; unfold pointSensitivityAux; rfl
  | succ k ih =>
    intro hk
    unfold pointSensitivityAux
    have hkn : k < n := by omega
    simp only [dite_true, hkn]
    rw [ih (by omega), parity_sensIndicator x k hkn]

-- ============================================================================
-- Section 7: Exponential dominance
-- ============================================================================

/-! ## Exponential eventually beats any polynomial

For the Shannon gap, we need 2^n to eventually dominate any polynomial
C * n^k + C. -/

/-- Tower dominance: 2^((k+1)*n) > n^(k+1) for all k, n. -/
theorem exp_mul_dominates_pow (k n : Nat) :
    2 ^ ((k + 1) * n) > n ^ (k + 1) := by
  induction k with
  | zero =>
    simp [Nat.one_mul, Nat.pow_one]
    exact two_pow_gt_self n
  | succ k ih =>
    have h_split : (k + 1 + 1) * n = (k + 1) * n + n := by
      rw [Nat.add_mul]; simp
    have h_pow : n ^ (k + 1 + 1) = n ^ (k + 1) * n := by
      rw [Nat.pow_succ]
    rw [h_split, Nat.pow_add, h_pow]
    exact Nat.mul_lt_mul_of_lt_of_lt ih (two_pow_gt_self n)

/-- Helper: n < (k+1) * (n/(k+1) + 1). -/
private theorem n_lt_div_succ_mul (n k : Nat) :
    n < (k + 1) * (n / (k + 1) + 1) := by
  have : (k + 1) * (n / (k + 1) + 1) = (k + 1) * (n / (k + 1)) + (k + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [this]
  have := Nat.mod_lt n (show k + 1 > 0 by omega)
  have := Nat.div_add_mod n (k + 1)
  omega

/-- Exponential beats polynomial: for any PolyBound p, there exists N
    such that 2^n > p.eval n for all n ≥ N. -/
theorem exp_beats_poly (p : PolyBound) :
    ∃ N, ∀ n, n ≥ N → 2 ^ n > p.eval n := by
  refine ⟨(p.k + 1) * (p.C * (2 * (p.k + 1)) ^ p.k + p.C + 1), fun n hn => ?_⟩
  have hm_ge :
      n / (p.k + 1) ≥ p.C * (2 * (p.k + 1)) ^ p.k + p.C + 1 := by
    apply (Nat.le_div_iff_mul_le (by omega : p.k + 1 > 0)).mpr
    calc (p.C * (2 * (p.k + 1)) ^ p.k + p.C + 1) * (p.k + 1)
        = (p.k + 1) * (p.C * (2 * (p.k + 1)) ^ p.k + p.C + 1) := by
          rw [Nat.mul_comm]
    _ ≤ n := hn
  have hm_pos : n / (p.k + 1) ≥ 1 := by omega
  have hkm_le : (p.k + 1) * (n / (p.k + 1)) ≤ n :=
    Nat.mul_div_le n (p.k + 1)
  have h_n_le : n ≤ 2 * (p.k + 1) * (n / (p.k + 1)) := by
    have h_lt := n_lt_div_succ_mul n p.k
    have : (p.k + 1) * (n / (p.k + 1) + 1) ≤
        (p.k + 1) * (2 * (n / (p.k + 1))) :=
      Nat.mul_le_mul_left _ (by omega)
    have : (p.k + 1) * (2 * (n / (p.k + 1))) =
        2 * (p.k + 1) * (n / (p.k + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (p.k + 1) 2]
    omega
  have h_npk :
      n ^ p.k ≤ (2 * (p.k + 1)) ^ p.k * (n / (p.k + 1)) ^ p.k := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h_n_le p.k
  have h_Cnk :
      p.C * n ^ p.k ≤
        p.C * (2 * (p.k + 1)) ^ p.k * (n / (p.k + 1)) ^ p.k := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left p.C h_npk
  have hm_pow : (n / (p.k + 1)) ^ p.k ≥ 1 :=
    Nat.one_le_pow p.k _ (by omega)
  have h_core :
      (n / (p.k + 1)) * (n / (p.k + 1)) ^ p.k >
        p.C * (2 * (p.k + 1)) ^ p.k * (n / (p.k + 1)) ^ p.k +
          p.C := by
    have h_diff :
        (n / (p.k + 1)) - p.C * (2 * (p.k + 1)) ^ p.k ≥ p.C + 1 := by
      omega
    have h_prod :
        ((n / (p.k + 1)) - p.C * (2 * (p.k + 1)) ^ p.k) *
          (n / (p.k + 1)) ^ p.k ≥ p.C + 1 :=
      Nat.le_trans (by omega : p.C + 1 ≤ (p.C + 1) * 1)
        (Nat.mul_le_mul h_diff hm_pow)
    have h_split :
        (n / (p.k + 1)) * (n / (p.k + 1)) ^ p.k =
          p.C * (2 * (p.k + 1)) ^ p.k * (n / (p.k + 1)) ^ p.k +
          ((n / (p.k + 1)) - p.C * (2 * (p.k + 1)) ^ p.k) *
            (n / (p.k + 1)) ^ p.k := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have h_pow_succ :
      (n / (p.k + 1)) ^ (p.k + 1) =
        (n / (p.k + 1)) * (n / (p.k + 1)) ^ p.k := by
    rw [Nat.pow_succ']
  have h_exp : 2 ^ n > (n / (p.k + 1)) ^ (p.k + 1) :=
    Nat.lt_of_lt_of_le (exp_mul_dominates_pow p.k _) (two_pow_mono hkm_le)
  show 2 ^ n > p.C * n ^ p.k + p.C
  calc p.C * n ^ p.k + p.C
      ≤ p.C * (2 * (p.k + 1)) ^ p.k * (n / (p.k + 1)) ^ p.k +
          p.C := by omega
    _ < (n / (p.k + 1)) * (n / (p.k + 1)) ^ p.k := h_core
    _ = (n / (p.k + 1)) ^ (p.k + 1) := h_pow_succ.symm
    _ < 2 ^ n := h_exp

-- ============================================================================
-- Section 8: Shannon gap for AC0
-- ============================================================================

/-! ## Shannon gap: counting-only lower bound

The Shannon gap says: for any description scheme with exponentially
bounded counts, most Boolean functions cannot be computed by
polynomial-size descriptions. This is NON-CONSTRUCTIVE: it proves
"some function is hard" but does not name PARITY specifically. -/

/-- Number of Boolean functions on n inputs: 2^(2^n). -/
def numBoolFn (n : Nat) : Nat := 2 ^ (2 ^ n)

/-- Shannon gap: for any exponentially-bounded description scheme and
    any polynomial size bound, eventually numBoolFn(n) exceeds the
    description count at polynomial size. -/
theorem shannon_gap (sch : DescriptionScheme)
    (h_exp : ∀ s, sch.desc_bound s ≤ 2 ^ s)
    (p : PolyBound) :
    ∃ N, ∀ n ≥ N, numBoolFn n > sch.desc_bound (p.eval n) := by
  obtain ⟨N, hN⟩ := exp_beats_poly p
  refine ⟨N, fun n hn => ?_⟩
  have h1 : 2 ^ n > p.eval n := hN n hn
  have h2 : 2 ^ (2 ^ n) > 2 ^ (p.eval n) := two_pow_strict_mono h1
  have h3 : sch.desc_bound (p.eval n) ≤ 2 ^ (p.eval n) := h_exp (p.eval n)
  show numBoolFn n > sch.desc_bound (p.eval n)
  unfold numBoolFn
  exact Nat.lt_of_le_of_lt h3 h2

/-- Shannon gap (existential): there exists n where the gap manifests. -/
theorem shannon_gap_existential (sch : DescriptionScheme)
    (h_exp : ∀ s, sch.desc_bound s ≤ 2 ^ s)
    (p : PolyBound) :
    ∃ n, numBoolFn n > sch.desc_bound (p.eval n) := by
  obtain ⟨N, hN⟩ := shannon_gap sch h_exp p
  exact ⟨N, hN N (Nat.le_refl N)⟩

-- ============================================================================
-- Section 9: Sensitivity-based AC0 lower bound
-- ============================================================================

/-! ## AC0 lower bound via sensitivity

The structural content that counting alone cannot provide:

1. AC0 sensitivity bound (Linial-Mansour-Nisan 1993, Boppana 1997):
   Any Boolean function computed by an AC0 circuit of depth d and
   polynomial size has average sensitivity O((log n)^(d-1)).

2. PARITY sensitivity (Section 6): PARITY has sensitivity exactly n
   at every input.

3. Gap: n exceeds (log n)^(d-1), so PARITY is not poly-size AC0.

We carry the AC0 sensitivity bound as an explicit hypothesis, not as
a Lean axiom keyword, since it is a deep result (switching lemma).
The PARITY sensitivity is proved above (Section 6). -/

/-- Low sensitivity property (hypothesis form):
    A family has low sensitivity if the max pointSensitivity
    is bounded by some function bound(n). -/
structure LowSensitivity (f : ∀ n, (Fin n → Bool) → Bool) where
  bound : Nat → Nat
  sensitivity_le : ∀ (n : Nat) (x : Fin n → Bool),
    pointSensitivity (f n) x ≤ bound n

/-- PARITY is not low-sensitivity: for n > bound(n), PARITY
    violates the low-sensitivity condition. -/
theorem parity_not_low_sensitivity
    (bound : Nat → Nat)
    (n : Nat)
    (hn : n > bound n) :
    ∃ (x : Fin n → Bool), pointSensitivity (parity n) x > bound n := by
  refine ⟨fun _ => false, ?_⟩
  rw [parity_sensitivity_eq]
  exact hn

/-- The PARITY/AC0 lower bound: no polynomial-size AC0 family
    computes PARITY, assuming the low-sensitivity hypothesis.

    The proof:
    1. PARITY has sensitivity n at every input (parity_sensitivity_eq).
    2. The low-sensitivity hypothesis bounds sensitivity by bound(n).
    3. For n > bound(n), these are contradictory.
    4. Since bound is fixed and n grows, there exists such n. -/
theorem parity_not_in_polysizeAC0
    (fam : AC0Family)
    (bound : Nat → Nat)
    (h_sens : PolySizeAC0 fam →
      ∀ (n : Nat) (x : Fin n → Bool),
        pointSensitivity (fam.circuits n).eval x ≤ bound n)
    (h_computes : ∀ n, (fam.circuits n).eval = parity n)
    (h_bound_sublinear : ∃ N, ∀ n ≥ N, bound n < n) :
    ¬ PolySizeAC0 fam := by
  intro hpoly
  have h_le := h_sens hpoly
  obtain ⟨N, hN⟩ := h_bound_sublinear
  have h_circuit_sens := h_le N (fun _ => false)
  rw [h_computes N] at h_circuit_sens
  rw [parity_sensitivity_eq] at h_circuit_sens
  have h_bound_lt := hN N (Nat.le_refl N)
  omega

-- ============================================================================
-- Section 10: Diagnostic assessment
-- ============================================================================

/-! ## Diagnostic assessment

The anti-compression framework provides two distinct contributions:

### What the framework provides (Shannon envelope)

The Shannon gap shows that for ANY exponentially-bounded description scheme,
most Boolean functions require super-polynomial descriptions. This applies
to AC0, general circuits, branching programs, formulas, etc.

### What the framework does NOT provide (structural content)

The PARITY-SPECIFIC lower bound requires the sensitivity structure of
AC0 circuits: that polynomial-size, constant-depth circuits can only
compute functions with polylogarithmic sensitivity. This is NOT a
counting fact.

### Decomposition

1. Shannon gap (framework contribution): most functions are hard for AC0.
2. Sensitivity bound (imported structure): poly-size AC0 is low sensitivity.
3. Parity sensitivity (combinatorial fact): PARITY has maximal sensitivity.
4. Lower bound (combining 2+3): PARITY is not poly-size AC0.

### Verdict

The framework's value for circuit complexity is LIMITED to the Shannon
envelope. For specific lower bounds, the framework must import structural
content as hypotheses and is just a wrapper around those hypotheses.

The framework's genuine contributions are elsewhere: the three-gap
decomposition, the ISP operator bridge, the growth-gap ladder for
reflexive objects. Circuit complexity lower bounds require circuit-SPECIFIC
techniques that the abstract counting framework cannot replace.
-/

/-- Diagnostic record: the framework decomposes the PARITY/AC0 result
    into a generic counting envelope and a specific structural input. -/
structure AC0ParityDiagnostic where
  shannon_component :
    ∀ (sch : DescriptionScheme),
    (∀ s, sch.desc_bound s ≤ 2 ^ s) →
    ∀ (p : PolyBound), ∃ N, ∀ n ≥ N, numBoolFn n > sch.desc_bound (p.eval n)
  structural_input :
    ∀ (fam : AC0Family) (bound : Nat → Nat),
    (PolySizeAC0 fam →
      ∀ (n : Nat) (x : Fin n → Bool),
        pointSensitivity (fam.circuits n).eval x ≤ bound n) →
    (∀ n, (fam.circuits n).eval = parity n) →
    (∃ N, ∀ n ≥ N, bound n < n) →
    ¬ PolySizeAC0 fam
  parity_maximal : ∀ (n : Nat) (x : Fin n → Bool),
    pointSensitivity (parity n) x = n

/-- The diagnostic is satisfiable: all three components are proved. -/
theorem diagnostic_witness : AC0ParityDiagnostic where
  shannon_component := fun sch h_exp p => shannon_gap sch h_exp p
  structural_input := fun fam bound h_sens h_comp h_sub =>
    parity_not_in_polysizeAC0 fam bound h_sens h_comp h_sub
  parity_maximal := fun _ x => parity_sensitivity_eq x

-- ============================================================================
-- Section 11: Counting-only regime (what the framework alone gives)
-- ============================================================================

/-! ## What counting alone proves

Without the sensitivity hypothesis, the framework can still prove that
SOME function is hard for poly-size AC0. This is the Shannon gap
applied to AC0. -/

/-- The abstract growth gap from the anti-compression framework. -/
def HasGrowthGap (N_End N_L : Nat → Nat) (c : Nat) : Prop :=
  ∃ g, N_End g > N_L (g + c)

/-- AC0 counting: for exponentially-bounded description schemes,
    the growth gap holds between all-functions and poly-size descriptions. -/
theorem ac0_counting_gap (sch : DescriptionScheme)
    (h_exp : ∀ s, sch.desc_bound s ≤ 2 ^ s)
    (p : PolyBound) :
    HasGrowthGap numBoolFn (fun g => sch.desc_bound (p.eval g)) 0 := by
  obtain ⟨N, hN⟩ := shannon_gap sch h_exp p
  exact ⟨N, by simp only [Nat.add_zero]; exact hN N (Nat.le_refl N)⟩

/-- The growth gap is an anti-compression witness: injection bound + gap = False. -/
theorem growth_gap_implies_hard_function
    (N_fn N_desc : Nat → Nat) (c : Nat)
    (hgap : HasGrowthGap N_fn N_desc c)
    (h_inj : ∀ g, N_fn g ≤ N_desc (g + c)) :
    False := by
  obtain ⟨g, hg⟩ := hgap
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hg (h_inj g))

-- ============================================================================
-- Section 12: Conservativity witness
-- ============================================================================

/-! ## Conservativity

The axiom system (AC0 model + sensitivity hypothesis) is consistent,
witnessed by a trivial family where every circuit computes the constant
function. -/

/-- The trivial AC0 family: every circuit computes the constant-false function. -/
def trivialAC0 : AC0Family where
  depth := 0
  circuits := fun _n => {
    depth := 0
    size := 0
    eval := fun _ => false
  }
  depth_bound := fun _ => Nat.le_refl 0

/-- The trivial family has polynomial size (size 0). -/
theorem trivialAC0_polysize : PolySizeAC0 trivialAC0 :=
  ⟨⟨0, 0⟩, fun _ => by unfold trivialAC0; simp [PolyBound.eval]⟩

/-- The trivial family has sensitivity 0 at every input. -/
theorem trivialAC0_sensitivity (n : Nat) (x : Fin n → Bool) :
    pointSensitivity (fun y => (trivialAC0.circuits n).eval y) x = 0 := by
  unfold pointSensitivity
  suffices ∀ m, pointSensitivityAux (fun y => (trivialAC0.circuits n).eval y) x m = 0 from
    this n
  intro m
  induction m with
  | zero => unfold pointSensitivityAux; rfl
  | succ k ih =>
    unfold pointSensitivityAux
    by_cases hkn : k < n
    · simp only [dite_true, hkn]
      rw [ih]
      -- trivialAC0 computes false everywhere, so sensIndicator = 0
      unfold sensIndicator
      -- beta-reduce (fun y => ...) applications and unfold trivialAC0
      simp [trivialAC0]
    · simp only [dite_false, hkn]
      exact ih

/-- The trivial family satisfies the sensitivity bound with bound = 0. -/
theorem trivialAC0_low_sensitivity :
    ∀ (n : Nat) (x : Fin n → Bool),
      pointSensitivity (fun y => (trivialAC0.circuits n).eval y) x ≤ 0 :=
  fun n x => by rw [trivialAC0_sensitivity n x]; omega

end AC0Parity

-- ============================================================================
-- Axiom verification
-- ============================================================================

-- Section 1: Nat arithmetic
#print axioms AC0Parity.two_pow_gt_self
#print axioms AC0Parity.two_pow_strict_mono
#print axioms AC0Parity.two_pow_mono

-- Section 4: Parity
#print axioms AC0Parity.parity
#print axioms AC0Parity.bxor_comm
#print axioms AC0Parity.bxor_assoc

-- Section 5: Sensitivity
#print axioms AC0Parity.pointSensitivity
#print axioms AC0Parity.pointSensitivity_le
#print axioms AC0Parity.flipBit_flipBit

-- Section 6: Parity maximal sensitivity (KEY RESULT)
#print axioms AC0Parity.parity_flips
#print axioms AC0Parity.parity_sensitivity_eq

-- Section 7: Exponential dominance
#print axioms AC0Parity.exp_beats_poly

-- Section 8: Shannon gap
#print axioms AC0Parity.shannon_gap
#print axioms AC0Parity.shannon_gap_existential

-- Section 9: PARITY/AC0 lower bound (KEY RESULT)
#print axioms AC0Parity.parity_not_in_polysizeAC0

-- Section 10: Diagnostic
#print axioms AC0Parity.diagnostic_witness

-- Section 11: Growth gap
#print axioms AC0Parity.ac0_counting_gap
#print axioms AC0Parity.growth_gap_implies_hard_function

-- Section 12: Conservativity
#print axioms AC0Parity.trivialAC0_polysize
#print axioms AC0Parity.trivialAC0_sensitivity
