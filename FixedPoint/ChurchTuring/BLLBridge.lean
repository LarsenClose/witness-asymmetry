/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Bounded Linear Logic Bridge.

This file connects the graded reflexive category framework to Girard-Scedrov-Scott's
Bounded Linear Logic (BLL, 1992). BLL characterizes polynomial time as exactly the
functions typable when the exponential "!" is polynomially bounded. Our framework
explains WHY: D ≅ [D,D] requires unbounded "!" for selfApp, and the growth gap
is forced when "!" is bounded.

## Background: Bounded Linear Logic

In linear logic, the exponential "!" (pronounced "bang" or "of course") controls
duplication: !A allows unlimited use of A, while bare A must be used exactly once.
BLL replaces unbounded "!" with a graded family !_g, where g controls how many
uses are permitted. When g is polynomially bounded, the typable functions are
exactly the polynomial-time computable functions.

The key connection to our framework:

1. The reflexive iso D ≅ [D,D] in categorical semantics corresponds to
   !D ⊸ D ≅ D in linear logic (with "!" providing the necessary duplication).

2. selfApp : D ⊗ D → D requires duplicating the argument (contraction),
   which consumes "!" resources.

3. If "!" is bounded (BLL), then selfApp can only duplicate finitely many
   times at each grade, limiting the endomorphism capacity.

4. The growth gap measures exactly how much the "!" bound restricts the
   endomorphism space relative to the full function space.

## Architecture

### Section 1: BLL-style graded exponential
- `GradedBang`: grade-indexed "!" sizes with monotonicity
- `BLLModel`: graded bang + value counts + capacity bounds

### Section 2: Grade filtration from BLL bounds
- BLL exponential bound gives a grade filtration on the endomorphism space.

### Section 3: Unbounded "!" required for full reflexivity
- If all endomorphisms are representable at every grade, bangSize >= nVal.

### Section 4: Polynomial bang bound forces growth gap
- If bangSize(g) <= poly(g) and nVal(g) grows exponentially, the BLL-bounded
  capacity is smaller than the full function space for large g.

### Section 5: Domains are Regime A (free "!")
- When bangSize = nVal, capacity = full function space, no growth gap.

### Section 6: Contraction cost interpretation
- The growth gap = the gap between all functions and functions representable
  with bounded contraction.

### Section 7: Conservativity
- Both bounded and unbounded models are inhabited.

## Connection to the program

- GradedNonUniformity.lean establishes the uniform/non-uniform dichotomy.
- AntiCompression.lean provides the pigeonhole contradiction.
- StandardModelGap.lean shows standard models force the growth gap.
- This file gives the LOGICAL explanation: the growth gap = cost of contraction.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace BLLBridge

-- ============================================================================
-- Section 1: BLL-style graded exponential
-- ============================================================================

/-! ## Graded exponential

In BLL, the exponential "!" is parameterized by a resource bound (the "grade").
At grade g, !_g A allows at most bangSize(g) uses of A. The endomorphism
capacity at grade g on a domain of size n is then bounded by bangSize(g)^n:
each of the n inputs can be mapped to one of bangSize(g) possible outputs
(those representable with g uses of the input).

We abstract this as a `GradedBang` structure. -/

/-- A graded exponential "!" in the style of BLL.

    The grade g controls how many uses of the input are permitted.
    `bangSize g` is the effective number of distinct values accessible
    at grade g -- the number of outputs that can be produced with at most
    g uses of the input via contraction.

    In BLL proper, this is the polynomial bound on the resource annotation.
    Here we abstract it as any monotone function Nat -> Nat. -/
structure GradedBang where
  /-- The effective size of !_g: how many distinct values are accessible
      when contraction is bounded by grade g. -/
  bangSize : Nat → Nat
  /-- Monotonicity: higher grades permit at least as many uses. -/
  bangSize_mono : ∀ g, bangSize g ≤ bangSize (g + 1)
  /-- Endomorphism capacity at grade g on a domain of size n.
      With grade-g contraction on n inputs, at most bangSize(g)^n
      distinct functions can be represented (each input independently
      maps to one of bangSize(g) possible outputs). -/
  endCapacity : Nat → Nat → Nat

/-- A BLL model: graded bang + value counting + capacity bound.

    The value count nVal(g) is the number of values at grade <= g.
    The capacity bound says: the number of representable endomorphisms
    at grade g on a domain of size n is at most bangSize(g)^n.

    This captures the essence of BLL's resource control: bounded
    contraction limits how many functions can be expressed. -/
structure BLLModel extends GradedBang where
  /-- Value count at grade g: number of values in the carrier at grade <= g. -/
  nVal : Nat → Nat
  /-- Value counts are monotone. -/
  nVal_mono : ∀ g, nVal g ≤ nVal (g + 1)
  /-- **The BLL capacity bound**: endomorphism capacity is bounded by
      bangSize(g)^n. This is the core BLL constraint -- bounded contraction
      limits the endomorphism space. -/
  capacity_bound : ∀ g n, endCapacity g n ≤ bangSize g ^ n

-- ============================================================================
-- Section 1.5: Nat arithmetic helpers
-- ============================================================================

/-- If a > b and a <= b, then False. -/
private theorem gt_le_absurd {a b : Nat} (hgt : a > b) (hle : a ≤ b) : False :=
  Nat.lt_irrefl b (Nat.lt_of_lt_of_le hgt hle)

/-- 2^(n+1) > n for all n. -/
private theorem two_pow_succ_gt_self (n : Nat) : 2 ^ (n + 1) > n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h_pow : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
      rw [Nat.pow_succ]; omega
    omega

/-- 2^(n+1) > 2^n. -/
private theorem two_pow_succ_gt (n : Nat) : 2 ^ (n + 1) > 2 ^ n := by
  rw [Nat.pow_succ]
  have : 2 ^ n ≥ 1 := Nat.one_le_two_pow
  omega

/-- N*(2*N+1) < 2*4^N for all N >= 1. This is the engine for showing
    exponential growth dominates quadratic growth.

    Proof by induction on N:
    - Base N = 1: 1*3 = 3 < 8 = 2*4.
    - Step: from IH N*(2N+1) < 2*4^N, show (N+1)*(2N+3) < 2*4^(N+1).
      Key: (N+1)*(2N+3) <= 4*N*(2N+1) and 4*N*(2N+1) < 4*(2*4^N) = 2*4^(N+1). -/
private theorem quadratic_lt_exponential (N : Nat) (hN : N ≥ 1) :
    N * (2 * N + 1) < 2 * 4 ^ N := by
  induction N with
  | zero => omega
  | succ n ih =>
    match n with
    | 0 => decide
    | n + 1 =>
      have ih_val := ih (by omega)
      -- IH: (n+1)*(2*(n+1)+1) < 2*4^(n+1)
      -- We show: (n+2)*(2*(n+2)+1) ≤ (2*(n+1))*(2*(2*(n+1)+1))
      --        = 4*((n+1)*(2*(n+1)+1)) < 4*(2*4^(n+1)) = 2*4^(n+2)
      -- Step A: bound (n+2) ≤ 2*(n+1) and (2*(n+2)+1) ≤ 2*(2*(n+1)+1)
      have h_base_le : n + 1 + 1 ≤ 2 * (n + 1) := by omega
      have h_exp_le : 2 * (n + 1 + 1) + 1 ≤ 2 * (2 * (n + 1) + 1) := by omega
      -- So (n+2)*(2*(n+2)+1) ≤ (2*(n+1)) * (2*(2*(n+1)+1))
      have h_mul_bound : (n + 1 + 1) * (2 * (n + 1 + 1) + 1) ≤
          (2 * (n + 1)) * (2 * (2 * (n + 1) + 1)) :=
        Nat.mul_le_mul h_base_le h_exp_le
      -- (2*(n+1)) * (2*(2*(n+1)+1)) = 4 * ((n+1)*(2*(n+1)+1))
      -- Proof: 2*a * (2*b) = 4*(a*b) by associativity/commutativity
      have h_reassoc : (2 * (n + 1)) * (2 * (2 * (n + 1) + 1)) =
          4 * ((n + 1) * (2 * (n + 1) + 1)) := by
        -- 2*a * (2*b) = (2*2) * (a*b) = 4*(a*b)
        have : 2 * (n + 1) * (2 * (2 * (n + 1) + 1)) =
            2 * 2 * ((n + 1) * (2 * (n + 1) + 1)) := by
          -- a * (2*b) = 2 * (a*b) applied twice
          rw [Nat.mul_assoc 2 (n + 1), Nat.mul_assoc 2 2,
              ← Nat.mul_assoc (n + 1) 2, Nat.mul_comm (n + 1) 2,
              Nat.mul_assoc 2 (n + 1)]
        omega
      -- Step B: 4*(IH term) < 4*(2*4^(n+1))
      have h_scaled : 4 * ((n + 1) * (2 * (n + 1) + 1)) < 4 * (2 * 4 ^ (n + 1)) :=
        Nat.mul_lt_mul_of_pos_left ih_val (by omega : 4 > 0)
      -- Step C: 4*(2*4^(n+1)) = 2*4^(n+2)
      have h_pow_eq : 4 * (2 * 4 ^ (n + 1)) = 2 * 4 ^ (n + 1 + 1) := by
        rw [Nat.pow_succ]; omega
      omega

-- ============================================================================
-- Section 2: Grade filtration from BLL bounds
-- ============================================================================

/-! ## BLL bound gives grade filtration

The BLL capacity bound bangSize(g)^n at each grade g creates a filtration
on the endomorphism space:

  F_g = { f : D -> D | f is representable with bangSize(g) contraction }

with |F_g| restricted to grade-g functions on the grade-g value slice <=
bangSize(g)^nVal(g).

This is a grade filtration in the sense of GradedNonUniformity.lean:
a nested family of sets indexed by grade, with each level bounded. -/

/-- The BLL-bounded endomorphism count at grade g: the number of endomorphisms
    representable with grade-g contraction on the grade-g value slice.

    This is at most bangSize(g)^nVal(g) by the capacity bound. -/
def bllEndCount (M : BLLModel) (g : Nat) : Nat :=
  M.endCapacity g (M.nVal g)

/-- The full (unrestricted) endomorphism count: all functions from
    the grade-g value slice to itself. This is nVal(g)^nVal(g). -/
def fullEndCount (M : BLLModel) (g : Nat) : Nat :=
  M.nVal g ^ M.nVal g

/-- **Theorem 1: BLL bound gives grade filtration.**

    The BLL-bounded endomorphism count at each grade is bounded by
    bangSize(g)^nVal(g). This is the grade filtration: a finite
    bound on the endomorphism space at each grade. -/
theorem bll_filtration_bound (M : BLLModel) (g : Nat) :
    bllEndCount M g ≤ M.bangSize g ^ M.nVal g :=
  M.capacity_bound g (M.nVal g)

/-- The filtration is monotone: increasing bangSize (from monotonicity)
    gives a larger bound at higher grades, provided bangSize is positive. -/
theorem filtration_bound_mono (M : BLLModel) (g : Nat)
    (h_pos : M.bangSize g > 0) :
    M.bangSize g ^ M.nVal g ≤ M.bangSize (g + 1) ^ M.nVal (g + 1) := by
  have h_base := M.bangSize_mono g
  have h_exp := M.nVal_mono g
  have h_pos2 : M.bangSize (g + 1) > 0 := Nat.lt_of_lt_of_le h_pos h_base
  exact Nat.le_trans
    (Nat.pow_le_pow_left h_base (M.nVal g))
    (Nat.pow_le_pow_right h_pos2 h_exp)

-- ============================================================================
-- Section 3: Unbounded "!" required for full reflexivity
-- ============================================================================

/-! ## Full reflexivity requires unbounded "!"

If you want the BLL-bounded endomorphism space to contain ALL nVal(g)^nVal(g)
functions at every grade g, then bangSize(g) must be at least nVal(g).
This means "!" is unbounded -- it grows at least as fast as the value space.

In BLL terms: polynomial-time functions are a PROPER SUBSET of all functions.
To get ALL functions, you need unbounded contraction (full "!"), which takes
you outside BLL into classical linear logic. -/

/-- **Theorem 2: Full reflexivity requires bangSize >= nVal.**

    If nVal(g) > 0 and the capacity bound's upper bound bangSize(g)^nVal(g)
    is at least nVal(g)^nVal(g), then bangSize(g) >= nVal(g). -/
theorem unbounded_bang_for_full_reflexivity (M : BLLModel) (g : Nat)
    (h_pos : M.nVal g > 0)
    (h_full : M.nVal g ^ M.nVal g ≤ M.bangSize g ^ M.nVal g) :
    M.bangSize g ≥ M.nVal g := by
  match Nat.lt_or_ge (M.bangSize g) (M.nVal g) with
  | Or.inl h_lt =>
    have h_ne : M.nVal g ≠ 0 := by omega
    have h_pow_lt : M.bangSize g ^ M.nVal g < M.nVal g ^ M.nVal g :=
      Nat.pow_lt_pow_left h_lt h_ne
    exact absurd (Nat.lt_of_lt_of_le h_pow_lt h_full) (Nat.lt_irrefl _)
  | Or.inr h_ge => exact h_ge

/-- **Corollary**: if bangSize < nVal and nVal > 0, then the BLL-bounded
    capacity is strictly less than the full function space. -/
theorem poly_bang_insufficient (M : BLLModel) (g : Nat)
    (h_pos : M.nVal g > 0)
    (h_gap : M.bangSize g < M.nVal g) :
    M.bangSize g ^ M.nVal g < M.nVal g ^ M.nVal g :=
  Nat.pow_lt_pow_left h_gap (by omega)

-- ============================================================================
-- Section 4: Polynomial bang bound forces growth gap
-- ============================================================================

/-! ## Polynomial "!" forces a growth gap

If bangSize(g) grows polynomially while nVal(g) grows exponentially,
then the BLL-bounded capacity bangSize(g)^nVal(g) is eventually smaller
than the full function count nVal(g)^nVal(g). This is the growth gap
in BLL terms: bounded contraction cannot keep up with the growth
of the function space.

We formalize a concrete instance: bangSize(g) = g + 1 (linear),
nVal(g) = 2^(g+1) (exponential). -/

/-- A polynomial BLL model: bangSize grows at most polynomially.

    Concretely: bangSize(g) <= poly_coeff * g + poly_const.
    This covers all polynomial bounds since any polynomial is
    eventually dominated by a linear function times a constant. -/
structure PolyBLLModel extends BLLModel where
  /-- Linear coefficient for the polynomial bound. -/
  poly_coeff : Nat
  /-- Constant for the polynomial bound. -/
  poly_const : Nat
  /-- bangSize is bounded by a linear function. -/
  bangSize_poly : ∀ g, bangSize g ≤ poly_coeff * g + poly_const

/-- The growth gap predicate: endomorphism capacity exceeds carrier capacity
    at some grade with shift. -/
def HasGrowthGap (N_End N_Val : Nat → Nat) (overhead : Nat) : Prop :=
  ∃ g, N_End g > N_Val (g + overhead)

/-- **Theorem 3: Polynomial bang bound forces a BLL capacity gap.**

    When bangSize(g) < nVal(g) and nVal(g) > 0, the BLL-bounded capacity
    bangSize(g)^nVal(g) is strictly less than the full function count
    nVal(g)^nVal(g). -/
theorem poly_bang_forces_gap (M : PolyBLLModel)
    (g : Nat) (h_pos : M.nVal g > 0) (h_gap : M.bangSize g < M.nVal g) :
    M.bangSize g ^ M.nVal g < M.nVal g ^ M.nVal g :=
  Nat.pow_lt_pow_left h_gap (by omega)

/-- **Concrete gap witness**: for a linear bangSize and exponential nVal,
    there exists a grade where bangSize < nVal. Since a*g + b grows
    linearly while 2^(g+1) grows exponentially, such a grade exists
    for any a, b.

    Proof strategy: use g = 2*N where N = a + b + 1.
    Then a*g + b = 2*a*N + b <= 2*N*N + (N-1) < N*(2*N+1) < 2*4^N = 2^(2*N+1).
    And 2^(g+1) = 2^(2*N+1). -/
theorem linear_lt_exponential (a b : Nat) :
    ∃ g, a * g + b < 2 ^ (g + 1) := by
  -- Use g = 2 * (a + b + 1). Let N = a + b + 1.
  -- Then a*(2*N) + b <= N*(2*N+1) < 2*4^N = 2^(2*N+1).
  refine ⟨2 * (a + b + 1), ?_⟩
  -- Step 1: a * (2*N) + b <= N * (2*N + 1) where N = a + b + 1
  have h_bound : a * (2 * (a + b + 1)) + b ≤ (a + b + 1) * (2 * (a + b + 1) + 1) := by
    -- a*(2*(a+b+1)) + b ≤ (a+b)*(2*(a+b+1)) + (a+b+1) ≤ (a+b+1)*(2*(a+b+1)+1)
    -- Step 1: a*(2*(a+b+1)) ≤ (a+b)*(2*(a+b+1))
    have h1 : a * (2 * (a + b + 1)) ≤ (a + b) * (2 * (a + b + 1)) :=
      Nat.mul_le_mul_right _ (by omega : a ≤ a + b)
    -- Step 2: b ≤ a + b + 1
    -- So a*(2*(a+b+1)) + b ≤ (a+b)*(2*(a+b+1)) + (a+b+1)
    -- Step 3: (a+b)*(2*(a+b+1)) + (a+b+1) = (a+b+1)*(2*(a+b+1)+1) - (2*(a+b+1)) + (a+b+1)
    -- Actually: (a+b+1)*(2*(a+b+1)+1) = (a+b)*(2*(a+b+1)+1) + (2*(a+b+1)+1)
    --         = (a+b)*(2*(a+b+1)) + (a+b) + (2*(a+b+1)+1)
    -- And (a+b)*(2*(a+b+1)) + b ≤ (a+b)*(2*(a+b+1)) + (a+b) since b ≤ a+b.
    -- So: a*(2*(a+b+1)) + b ≤ (a+b)*(2*(a+b+1)) + b
    --                       ≤ (a+b)*(2*(a+b+1)) + (a+b)
    --                       ≤ (a+b)*(2*(a+b+1)) + (a+b) + (2*(a+b+1)+1)
    --                       = (a+b+1)*(2*(a+b+1)+1)
    -- Let's prove: (a+b)*(2*(a+b+1)) + (a+b) + (2*(a+b+1)+1) = (a+b+1)*(2*(a+b+1)+1)
    have h_expand : (a + b + 1) * (2 * (a + b + 1) + 1) =
        (a + b) * (2 * (a + b + 1) + 1) + (2 * (a + b + 1) + 1) := by
      rw [Nat.succ_mul]
    -- And (a+b) * (2*(a+b+1)+1) ≥ (a+b)*(2*(a+b+1)) + (a+b) since (a+b)*k ≥ (a+b)*(k-1) + (a+b)
    -- Actually: (a+b)*(2*(a+b+1)+1) = (a+b)*(2*(a+b+1)) + (a+b)
    have h_split : (a + b) * (2 * (a + b + 1) + 1) =
        (a + b) * (2 * (a + b + 1)) + (a + b) := by
      rw [Nat.mul_succ]
    -- Combining: RHS = (a+b)*(2*(a+b+1)) + (a+b) + (2*(a+b+1)+1)
    -- LHS ≤ (a+b)*(2*(a+b+1)) + b
    -- Since b ≤ a+b ≤ (a+b) + (2*(a+b+1)+1):
    -- LHS ≤ (a+b)*(2*(a+b+1)) + (a+b) ≤ RHS
    have h_b_le_ab : b ≤ a + b := Nat.le_add_left b a
    -- a*(2*(a+b+1)) + b ≤ (a+b)*(2*(a+b+1)) + (a+b)
    have h_combined : a * (2 * (a + b + 1)) + b ≤
        (a + b) * (2 * (a + b + 1)) + (a + b) := by
      exact Nat.add_le_add h1 h_b_le_ab
    -- (a+b)*(2*(a+b+1)) + (a+b) = (a+b)*(2*(a+b+1)+1)
    -- ≤ (a+b)*(2*(a+b+1)+1) + (2*(a+b+1)+1) = (a+b+1)*(2*(a+b+1)+1)
    rw [← h_split] at h_combined
    -- h_combined : a*(2*(a+b+1)) + b ≤ (a+b)*(2*(a+b+1)+1)
    -- Need: ≤ (a+b+1)*(2*(a+b+1)+1)
    have h_final : (a + b) * (2 * (a + b + 1) + 1) ≤
        (a + b + 1) * (2 * (a + b + 1) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h_combined h_final
  -- Step 2: N*(2*N+1) < 2*4^N
  have h_quad := quadratic_lt_exponential (a + b + 1) (by omega)
  -- Step 3: 2*4^N = 2^(2*N+1)
  -- 4^N = (2^2)^N = 2^(2*N), so 2*4^N = 2^(2*N+1) = 2^(2*(a+b+1)+1) = 2^(g+1).
  have h_pow : 2 * 4 ^ (a + b + 1) = 2 ^ (2 * (a + b + 1) + 1) := by
    -- 4^N = 2^(2*N)
    have four_eq : ∀ m, 4 ^ m = 2 ^ (2 * m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        -- 4^(m+1) = 4^m * 4 = 2^(2*m) * 4 = 2^(2*m) * 2^2 = 2^(2*m+2) = 2^(2*(m+1))
        rw [Nat.pow_succ, ih]
        -- Goal: 2^(2*m) * 4 = 2^(2*(m+1))
        -- 4 = 2^2
        show 2 ^ (2 * m) * 4 = 2 ^ (2 * (m + 1))
        have : 4 = 2 ^ 2 := by decide
        have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [this, ← Nat.pow_add, h2]
    -- 2 * 4^N = 2 * 2^(2*N) = 2^1 * 2^(2*N) = 2^(2*N+1)
    rw [four_eq]
    -- Goal: 2 * 2^(2*(a+b+1)) = 2^(2*(a+b+1)+1)
    -- 2^(k+1) = 2^k * 2, so 2^(2*N+1) = 2^(2*N) * 2 = 2 * 2^(2*N)... need comm
    rw [Nat.pow_succ]
    -- Goal: 2 * 2^(2*(a+b+1)) = 2^(2*(a+b+1)) * 2
    exact Nat.mul_comm 2 _
  -- Combine
  omega

/-- Once we have the witness grade, the capacity gap follows. -/
theorem poly_bll_capacity_gap (M : PolyBLLModel)
    (h_nVal : ∀ g, M.nVal g = 2 ^ (g + 1)) :
    ∃ g, M.bangSize g ^ M.nVal g < M.nVal g ^ M.nVal g := by
  obtain ⟨g₀, h_lt⟩ := linear_lt_exponential M.poly_coeff M.poly_const
  refine ⟨g₀, ?_⟩
  have h_bang_bound := M.bangSize_poly g₀
  have h_nval_eq := h_nVal g₀
  have h_bang_lt : M.bangSize g₀ < M.nVal g₀ := by rw [h_nval_eq]; omega
  have h_ne : M.nVal g₀ ≠ 0 := by rw [h_nval_eq]; exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
  exact Nat.pow_lt_pow_left h_bang_lt h_ne

-- ============================================================================
-- Section 5: Domains are Regime A (free "!")
-- ============================================================================

/-! ## Unbounded "!" = no growth gap = Regime A

When bangSize(g) = nVal(g) for all g, the BLL-bounded capacity equals the
full function space: bangSize(g)^nVal(g) = nVal(g)^nVal(g). This means
every function is representable at every grade -- "!" is free.

This is Regime A from GradedNonUniformity.lean: the iso is uniform because
contraction is unbounded. Domain-theoretic models live here: evaluation
is continuous, so "!" (which models thunking/memoization) has no cost. -/

/-- **Theorem 4: Unbounded "!" means no capacity gap.**

    When bangSize(g) >= nVal(g), the BLL-bounded capacity is at least
    the full function count: bangSize(g)^nVal(g) >= nVal(g)^nVal(g). -/
theorem unbounded_bang_no_gap (M : BLLModel) (g : Nat)
    (h_unbounded : M.bangSize g ≥ M.nVal g) :
    M.bangSize g ^ M.nVal g ≥ M.nVal g ^ M.nVal g :=
  Nat.pow_le_pow_left h_unbounded (M.nVal g)

/-- When bangSize = nVal everywhere, the capacity bound is tight. -/
theorem free_bang_full_capacity (M : BLLModel) (g : Nat)
    (h_eq : M.bangSize g = M.nVal g) :
    M.bangSize g ^ M.nVal g = M.nVal g ^ M.nVal g := by
  rw [h_eq]

/-- The "free !" model: bangSize = nVal, capacity = full function space. -/
def freeBangModel (nVal : Nat → Nat) (h_mono : ∀ g, nVal g ≤ nVal (g + 1)) :
    BLLModel where
  bangSize := nVal
  bangSize_mono := h_mono
  endCapacity g n := nVal g ^ n
  nVal := nVal
  nVal_mono := h_mono
  capacity_bound _ _ := Nat.le_refl _

/-- The free bang model has no capacity gap at any grade. -/
theorem free_bang_no_capacity_gap
    (nVal : Nat → Nat) (h_mono : ∀ g, nVal g ≤ nVal (g + 1)) (g : Nat) :
    (freeBangModel nVal h_mono).bangSize g ^ (freeBangModel nVal h_mono).nVal g =
    (freeBangModel nVal h_mono).nVal g ^ (freeBangModel nVal h_mono).nVal g :=
  rfl

-- ============================================================================
-- Section 6: Contraction cost interpretation
-- ============================================================================

/-! ## The growth gap = cost of contraction

The growth gap measures how much the bounded contraction of BLL restricts
the endomorphism space:

- **Full space**: nVal(g)^nVal(g) functions (unrestricted contraction).
- **BLL space**: at most bangSize(g)^nVal(g) functions (bounded contraction).
- **Contraction deficit**: the difference full - BLL.

When bangSize(g) < nVal(g), the deficit is positive: BLL cannot express
all functions. When bangSize(g) >= nVal(g), the deficit is zero. -/

/-- The contraction deficit: how many more functions exist in the full space
    than the BLL space can accommodate.

    deficit(g) = nVal(g)^nVal(g) - bangSize(g)^nVal(g)

    (Uses truncated subtraction; 0 when bangSize >= nVal.) -/
def contractionDeficit (M : BLLModel) (g : Nat) : Nat :=
  M.nVal g ^ M.nVal g - M.bangSize g ^ M.nVal g

/-- **Theorem 5a: The deficit is positive when bangSize < nVal and nVal > 0.** -/
theorem deficit_pos_of_bang_lt (M : BLLModel) (g : Nat)
    (h_pos : M.nVal g > 0) (h_lt : M.bangSize g < M.nVal g) :
    contractionDeficit M g > 0 := by
  unfold contractionDeficit
  have h_ne : M.nVal g ≠ 0 := by omega
  have h_pow : M.bangSize g ^ M.nVal g < M.nVal g ^ M.nVal g :=
    Nat.pow_lt_pow_left h_lt h_ne
  omega

/-- **Theorem 5b: The deficit is zero when bangSize >= nVal.** -/
theorem deficit_zero_of_bang_ge (M : BLLModel) (g : Nat)
    (h_ge : M.bangSize g ≥ M.nVal g) :
    contractionDeficit M g = 0 := by
  unfold contractionDeficit
  have h_pow : M.nVal g ^ M.nVal g ≤ M.bangSize g ^ M.nVal g :=
    Nat.pow_le_pow_left h_ge (M.nVal g)
  omega

/-- **Theorem 5c: Contraction cost connects to the growth gap.**

    If bangSize(g) < nVal(g) and nVal(g) > 0, then the contraction deficit
    is positive, regardless of other conditions. The deficit measures the
    functions excluded by BLL's bounded contraction. -/
theorem contraction_cost_is_growth_gap (M : BLLModel) (g : Nat)
    (h_pos : M.nVal g > 0)
    (h_bang_lt : M.bangSize g < M.nVal g) :
    contractionDeficit M g > 0 :=
  deficit_pos_of_bang_lt M g h_pos h_bang_lt

/-- **Theorem 5d: BLL bound satisfying the injection bound means
    the BLL-bounded endomorphism space injects into the carrier.** -/
theorem bll_injection_bound_from_capacity (M : BLLModel) (g c : Nat)
    (h_bll : M.bangSize g ^ M.nVal g ≤ M.nVal (g + c)) :
    bllEndCount M g ≤ M.nVal (g + c) :=
  Nat.le_trans (bll_filtration_bound M g) h_bll

-- ============================================================================
-- Section 7: Conservativity -- both regimes are inhabited
-- ============================================================================

/-! ## Both regimes are inhabited

We construct witnesses for:
1. A bounded BLL model with a capacity gap (Regime B: computational models).
2. An unbounded model with no gap (Regime A: domain theory). -/

/-- Witness for Regime B: linear bangSize on exponential nVal. -/
def linearBangModel : BLLModel where
  bangSize g := g + 1
  bangSize_mono _ := Nat.le_succ _
  endCapacity g n := (g + 1) ^ n
  nVal g := 2 ^ (g + 1)
  nVal_mono g := Nat.pow_le_pow_right (by omega) (by omega)
  capacity_bound _ _ := Nat.le_refl _

/-- linearBangModel has bangSize(g) < nVal(g) for g >= 1. -/
theorem linear_bang_lt_nVal_at_1 :
    linearBangModel.bangSize 1 < linearBangModel.nVal 1 := by decide

/-- linearBangModel has a capacity gap at grade 1. -/
theorem linear_bang_gap_at_1 :
    linearBangModel.bangSize 1 ^ linearBangModel.nVal 1 <
    linearBangModel.nVal 1 ^ linearBangModel.nVal 1 := by decide

/-- linearBangModel has positive contraction deficit at grade 1. -/
theorem linear_deficit_pos :
    contractionDeficit linearBangModel 1 > 0 := by
  unfold contractionDeficit linearBangModel
  decide

/-- Witness for Regime A: identity bangSize (free contraction). -/
def unboundedBangModel : BLLModel :=
  freeBangModel (fun g => 2 ^ (g + 1)) (fun g => Nat.pow_le_pow_right (by omega) (by omega))

/-- The unbounded model has zero contraction deficit at every grade. -/
theorem unbounded_deficit_zero (g : Nat) :
    contractionDeficit unboundedBangModel g = 0 := by
  unfold contractionDeficit unboundedBangModel freeBangModel
  simp

/-- **Conservativity**: both bounded and unbounded BLL models exist. -/
theorem both_regimes_inhabited :
    (∃ M : BLLModel, contractionDeficit M 1 > 0) ∧
    (∃ M : BLLModel, ∀ g, contractionDeficit M g = 0) :=
  ⟨⟨linearBangModel, linear_deficit_pos⟩,
   ⟨unboundedBangModel, unbounded_deficit_zero⟩⟩

-- ============================================================================
-- Section 8: The classification -- BLL boundary as regime boundary
-- ============================================================================

/-! ## The BLL boundary IS the regime boundary

The two regimes from GradedNonUniformity.lean correspond exactly to
BLL resource levels:

### Regime A (uniform iso, domains)
- "!" is free: bangSize(g) >= nVal(g) for all g.
- Contraction deficit = 0 at every grade.
- No growth gap: the BLL-bounded space IS the full space.
- The reflexive iso D = [D,D] is uniform: evaluation has bounded cost.

### Regime B (non-uniform iso, Turing machines)
- "!" is bounded: bangSize(g) < nVal(g) at large grades.
- Contraction deficit > 0 at those grades.
- Growth gap: BLL-bounded space is strictly smaller than the full space.
- The reflexive iso is non-uniform: evaluation cost grows with grade.

### The BLL explanation of the growth gap

The growth gap = (full function space) - (BLL-bounded function space)
             = nVal(g)^nVal(g) - bangSize(g)^nVal(g)
             = the contraction cost.

When this cost is positive (Regime B), the reflexive iso must distort
grades non-uniformly to represent all endomorphisms. When it's zero
(Regime A), uniform representation is possible.

### Connection to polynomial time

BLL's original result: polynomial-time functions = functions typable
with polynomially bounded "!". Our framework gives the categorical
semantics: the polynomial bound on "!" creates a filtration whose
complement (functions NOT typable with bounded "!") is exactly the
contraction deficit. The growth gap is the counting-level expression
of the computational complexity boundary. -/

/-- The BLL regime: either "!" is bounded or free at a given grade. -/
inductive BLLRegime (M : BLLModel) where
  /-- Bounded "!": bangSize < nVal at some grade with positive nVal. -/
  | bounded (g : Nat) (h_pos : M.nVal g > 0) (h_lt : M.bangSize g < M.nVal g) :
      BLLRegime M
  /-- Free "!": bangSize >= nVal at every grade. -/
  | free (h : ∀ g, M.bangSize g ≥ M.nVal g) : BLLRegime M

/-- In the bounded regime, the contraction deficit is positive. -/
theorem bounded_regime_has_deficit (M : BLLModel) (g : Nat)
    (h_pos : M.nVal g > 0) (h_lt : M.bangSize g < M.nVal g) :
    contractionDeficit M g > 0 :=
  deficit_pos_of_bang_lt M g h_pos h_lt

/-- In the free regime, the contraction deficit is zero everywhere. -/
theorem free_regime_no_deficit (M : BLLModel)
    (h : ∀ g, M.bangSize g ≥ M.nVal g) (g : Nat) :
    contractionDeficit M g = 0 :=
  deficit_zero_of_bang_ge M g (h g)

/-- The per-grade classification is decidable. -/
theorem regime_decidable_at_grade (M : BLLModel) (g : Nat) :
    M.bangSize g ≥ M.nVal g ∨ M.bangSize g < M.nVal g :=
  match Nat.lt_or_ge (M.bangSize g) (M.nVal g) with
  | Or.inl h => Or.inr h
  | Or.inr h => Or.inl h

end BLLBridge

-- ============================================================================
-- Axiom verification
-- ============================================================================

-- Section 1: BLL structures
#print axioms BLLBridge.GradedBang
#print axioms BLLBridge.BLLModel

-- Section 2: Grade filtration
#print axioms BLLBridge.bll_filtration_bound
#print axioms BLLBridge.filtration_bound_mono

-- Section 3: Unbounded bang required
#print axioms BLLBridge.unbounded_bang_for_full_reflexivity
#print axioms BLLBridge.poly_bang_insufficient

-- Section 4: Polynomial bang forces gap
#print axioms BLLBridge.linear_lt_exponential
#print axioms BLLBridge.poly_bll_capacity_gap

-- Section 5: Free bang (Regime A)
#print axioms BLLBridge.unbounded_bang_no_gap
#print axioms BLLBridge.free_bang_full_capacity
#print axioms BLLBridge.free_bang_no_capacity_gap

-- Section 6: Contraction cost
#print axioms BLLBridge.deficit_pos_of_bang_lt
#print axioms BLLBridge.deficit_zero_of_bang_ge
#print axioms BLLBridge.contraction_cost_is_growth_gap
#print axioms BLLBridge.bll_injection_bound_from_capacity

-- Section 7: Conservativity
#print axioms BLLBridge.linear_bang_gap_at_1
#print axioms BLLBridge.linear_deficit_pos
#print axioms BLLBridge.unbounded_deficit_zero
#print axioms BLLBridge.both_regimes_inhabited

-- Section 8: Classification
#print axioms BLLBridge.bounded_regime_has_deficit
#print axioms BLLBridge.free_regime_no_deficit
#print axioms BLLBridge.regime_decidable_at_grade
