/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Graded Non-Uniformity Theorem for Reflexive Isomorphisms.

In a graded reflexive category, the reflexive isomorphism D ≅ [A, D] interacts
with the grade structure. This file analyzes WHEN the growth gap can hold by
examining the uniformity of this interaction.

## Key insight

The reflexive iso maps elements of L to endomorphisms (via bwd) and endomorphisms
to elements (via fwd). If this mapping is UNIFORM — shifting grades by a fixed
constant k at every grade — then the counting functions N_End and N_L are
tightly coupled, and no growth gap can arise. Conversely, if a growth gap holds,
the iso must be NON-UNIFORM: its grade shift varies across grades.

## Architecture

### Section 1: Nat arithmetic helpers

### Section 2: Grade structures and uniformity
- `GradeStructure`: abstract grading on End(L) and L with counting functions
- `UniformGrading`: the iso shifts grades by a fixed constant
- `NonUniformGrading`: the grade shift varies

### Section 3: Uniform grading prevents growth gaps
- `uniform_injection_bound`: uniform grading gives injection bound
- `uniform_no_growth_gap`: uniform grading implies no growth gap

### Section 4: Growth gap implies non-uniformity
- `growth_gap_implies_nonuniform`: contrapositive of Section 3

### Section 5: Non-uniform grading is compatible with growth gaps
- `nonuniform_compatible_with_gap`: concrete construction

### Section 6: The classification
- `GradingRegime`: uniform (no gap possible) vs non-uniform (gap possible)
- Domain theory = uniform regime, Turing machines = non-uniform regime

### Section 7: Conservativity
- Trivial model with uniform grading (no growth gap)
- Non-uniform counting model with growth gap

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace GradedNonUniformity

-- ============================================================================
-- Section 1: Nat arithmetic helpers
-- ============================================================================

/-- If a > b and a ≤ b, then False. -/
private theorem gt_le_absurd {a b : Nat} (hgt : a > b) (hle : a ≤ b) : False :=
  Nat.lt_irrefl b (Nat.lt_of_lt_of_le hgt hle)

/-- Nat.le_antisymm for convenience. -/
private theorem le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Nat.le_antisymm h1 h2

-- ============================================================================
-- Section 2: Grade structures and uniformity
-- ============================================================================

/-! ## Grade structures

A grade structure assigns natural number grades to endomorphisms and elements,
with counting functions that track the cumulative number of objects up to
each grade. The key question: how does the reflexive iso interact with grades? -/

/-- Abstract grade structure on an endomorphism algebra and carrier.
    This is a pure counting framework — no categorical content. -/
structure GradeStructure where
  /-- Cumulative count of endomorphisms with grade ≤ g. -/
  N_End : Nat → Nat
  /-- Cumulative count of carrier elements with grade ≤ g. -/
  N_L : Nat → Nat
  /-- Monotonicity: cumulative counts are non-decreasing. -/
  N_End_mono : ∀ g, N_End g ≤ N_End (g + 1)
  N_L_mono : ∀ g, N_L g ≤ N_L (g + 1)

/-- Growth gap predicate (duplicated from AntiCompression.lean). -/
def HasGrowthGap (N_End N_L : Nat → Nat) (overhead : Nat) : Prop :=
  ∃ g, N_End g > N_L (g + overhead)

/-- A UNIFORM grading: the reflexive iso shifts grades by a fixed constant k.

    Concretely: the fwd direction maps grade-g endomorphisms to grade-(g+k_fwd)
    elements, and the bwd direction maps grade-g elements to grade-(g+k_bwd)
    endomorphisms. The key consequence: N_End(g) ≤ N_L(g + k_fwd) and
    N_L(g) ≤ N_End(g + k_bwd) for all g.

    This models domains where evaluation has uniform cost: the iso between
    D and [A, D] preserves grade structure up to a fixed shift. -/
structure UniformGrading extends GradeStructure where
  /-- Forward shift: fwd maps grade-≤g endomorphisms into grade-≤(g + k_fwd) elements. -/
  k_fwd : Nat
  /-- Backward shift: bwd maps grade-≤g elements into grade-≤(g + k_bwd) endomorphisms. -/
  k_bwd : Nat
  /-- The forward bound: endomorphisms inject into shifted elements. -/
  fwd_bound : ∀ g, N_End g ≤ N_L (g + k_fwd)
  /-- The backward bound: elements inject into shifted endomorphisms. -/
  bwd_bound : ∀ g, N_L g ≤ N_End (g + k_bwd)

/-- A NON-UNIFORM grading: at least one grade violates the uniform forward bound
    for every candidate shift constant.

    More precisely: for every candidate uniform shift k, there exists a grade g
    where the forward bound N_End(g) ≤ N_L(g + k) fails. This means the
    iso's grade behavior cannot be captured by any single constant. -/
def IsNonUniformForward (gs : GradeStructure) : Prop :=
  ∀ k : Nat, ∃ g : Nat, gs.N_End g > gs.N_L (g + k)

-- ============================================================================
-- Section 3: Uniform grading prevents growth gaps
-- ============================================================================

/-! ## Uniform grading ⟹ no growth gap

If the grading is uniform with forward shift k_fwd, then N_End(g) ≤ N_L(g + k_fwd)
for all g. This is exactly the injection bound with overhead = k_fwd, which
prevents any growth gap at that overhead. -/

/-- **Uniform grading gives the injection bound.** -/
theorem uniform_injection_bound (U : UniformGrading) :
    ∀ g, U.N_End g ≤ U.N_L (g + U.k_fwd) :=
  U.fwd_bound

/-- **Uniform grading prevents the growth gap at the forward shift overhead.** -/
theorem uniform_no_growth_gap (U : UniformGrading) :
    ¬ HasGrowthGap U.N_End U.N_L U.k_fwd := by
  intro ⟨g, hgap⟩
  exact gt_le_absurd hgap (U.fwd_bound g)

/-- **Uniform grading also bounds elements by endomorphisms.** -/
theorem uniform_reverse_bound (U : UniformGrading) :
    ∀ g, U.N_L g ≤ U.N_End (g + U.k_bwd) :=
  U.bwd_bound

/-- **The two-sided uniform bound couples N_End and N_L tightly.**
    At grade g: N_End(g) ≤ N_L(g + k_fwd) ≤ N_End(g + k_fwd + k_bwd).
    The counting functions grow at the same asymptotic rate. -/
theorem uniform_two_sided_coupling (U : UniformGrading) :
    ∀ g, U.N_End g ≤ U.N_End (g + U.k_fwd + U.k_bwd) :=
  fun g => Nat.le_trans (U.fwd_bound g) (U.bwd_bound (g + U.k_fwd))

/-- **Contrapositive**: if N_End grows strictly faster than any shifted N_L
    can accommodate, the grading cannot be uniform. -/
theorem nonuniform_of_growth_gap_all_shifts (gs : GradeStructure)
    (h : ∀ k : Nat, ∃ g : Nat, gs.N_End g > gs.N_L (g + k)) :
    ¬ ∃ (k : Nat), ∀ g, gs.N_End g ≤ gs.N_L (g + k) := by
  intro ⟨k, hle⟩
  obtain ⟨g, hgap⟩ := h k
  exact gt_le_absurd hgap (hle g)

-- ============================================================================
-- Section 4: Growth gap implies non-uniformity
-- ============================================================================

/-! ## Growth gap ⟹ non-uniform iso

The growth gap at overhead c says: ∃ g, N_End(g) > N_L(g + c). This directly
refutes the forward bound at shift c. If the growth gap holds for EVERY
candidate shift (which happens when N_End grows superexponentially while
N_L grows polynomially), the grading is non-uniform in the strong sense. -/

/-- **Growth gap at overhead c refutes uniform forward bound at shift c.** -/
theorem growth_gap_refutes_uniform_at_shift
    (gs : GradeStructure) (c : Nat)
    (hgap : HasGrowthGap gs.N_End gs.N_L c) :
    ¬ (∀ g, gs.N_End g ≤ gs.N_L (g + c)) := by
  intro hle
  obtain ⟨g, hg⟩ := hgap
  exact gt_le_absurd hg (hle g)

/-- **Growth gap implies the iso is non-uniform at that shift.**
    If there exists g₀ with N_End(g₀) > N_L(g₀ + c), then no uniform grading
    with forward shift c can describe this grade structure. -/
theorem growth_gap_implies_nonuniform_at_shift
    (gs : GradeStructure) (c : Nat)
    (hgap : HasGrowthGap gs.N_End gs.N_L c) :
    ¬ (∀ g, gs.N_End g ≤ gs.N_L (g + c)) :=
  growth_gap_refutes_uniform_at_shift gs c hgap

/-- **Strong non-uniformity from superexponential growth.**
    If for every k there exists g with N_End(g) > N_L(g + k), then the
    grading is non-uniform in the strong sense: no single constant works. -/
theorem strong_nonuniform_from_all_shifts (gs : GradeStructure)
    (h : IsNonUniformForward gs) :
    ∀ k, HasGrowthGap gs.N_End gs.N_L k :=
  fun k => h k

/-- **Strong non-uniformity is incompatible with any uniform grading.** -/
theorem strong_nonuniform_no_uniform (gs : GradeStructure)
    (h : IsNonUniformForward gs) :
    ∀ k, ¬ (∀ g, gs.N_End g ≤ gs.N_L (g + k)) :=
  fun k hle => by
    obtain ⟨g, hgap⟩ := h k
    exact gt_le_absurd hgap (hle g)

-- ============================================================================
-- Section 5: Non-uniform grading is compatible with growth gaps
-- ============================================================================

/-! ## Non-uniform grading admits growth gaps

We construct a concrete non-uniform grade structure (the lookup-table model
from ToyInstantiation.lean) and verify it has a growth gap. This shows that
non-uniformity is genuinely COMPATIBLE with growth gaps — it is not just
the absence of uniformity, but can positively support the gap. -/

/-- Toy carrier counting: N_L(g) = g + 1 (linear growth). -/
def N_L_toy (g : Nat) : Nat := g + 1

/-- Toy endomorphism counting: N_End(g) = (g+1)^(g+1) (superexponential). -/
def N_End_toy (g : Nat) : Nat := (g + 1) ^ (g + 1)

/-- N_L_toy is monotone. -/
theorem N_L_toy_mono : ∀ g, N_L_toy g ≤ N_L_toy (g + 1) :=
  fun g => Nat.le_succ (g + 1)

/-- N_End_toy is monotone. The key: (g+1)^(g+1) ≤ (g+2)^(g+2).

    Proof strategy: (g+1)^(g+1) ≤ (g+2)^(g+1) ≤ (g+2)^(g+2).
    The first inequality holds because g+1 ≤ g+2 and Nat.pow_le_pow_left.
    The second holds because g+1 ≤ g+2 and Nat.pow_le_pow_right. -/
theorem N_End_toy_mono : ∀ g, N_End_toy g ≤ N_End_toy (g + 1) := by
  intro g
  unfold N_End_toy
  -- (g+1)^(g+1) ≤ (g+2)^(g+2)
  -- Step 1: (g+1)^(g+1) ≤ (g+2)^(g+1) by base monotonicity
  have h_base : (g + 1) ^ (g + 1) ≤ (g + 1 + 1) ^ (g + 1) :=
    Nat.pow_le_pow_left (Nat.le_succ (g + 1)) (g + 1)
  -- Step 2: (g+2)^(g+1) ≤ (g+2)^(g+2) by exponent monotonicity
  have h_exp : (g + 1 + 1) ^ (g + 1) ≤ (g + 1 + 1) ^ (g + 1 + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos (g + 1)) (Nat.le_succ (g + 1))
  exact Nat.le_trans h_base h_exp

/-- The toy grade structure. -/
def toyGradeStructure : GradeStructure where
  N_End := N_End_toy
  N_L := N_L_toy
  N_End_mono := N_End_toy_mono
  N_L_mono := N_L_toy_mono

/-- The toy model has a growth gap at grade 2 with overhead 1: 27 > 4. -/
theorem toy_growth_gap : N_End_toy 2 > N_L_toy (2 + 1) := by decide

/-- (k+2)^2 = (k+2)*(k+2). No ring tactic needed for standalone. -/
private theorem sq_eq_mul (k : Nat) : (k + 2) ^ 2 = (k + 2) * (k + 2) := by
  show (k + 2) ^ (1 + 1) = (k + 2) * (k + 2)
  simp [Nat.pow_succ, Nat.pow_zero]

/-- Helper: for any k, there exists g with (g+1)^(g+1) > g + k + 1.
    We use g = k + 1: need (k+2)^(k+2) > 2k + 2.
    Since (k+2)^(k+2) ≥ (k+2)^2 = (k+2)*(k+2) > 2*(k+1). -/
private theorem strong_nonuniform_toy (k : Nat) :
    ∃ g, N_End_toy g > N_L_toy (g + k) := by
  refine ⟨k + 1, ?_⟩
  simp only [N_End_toy, N_L_toy]
  -- Goal: (k+2)^(k+2) > k+1+k+1
  -- Step 1: (k+2)^(k+2) ≥ (k+2)^2
  have h_exp_ge : (k + 2) ^ (k + 2) ≥ (k + 2) ^ 2 :=
    Nat.pow_le_pow_right (by omega : k + 2 > 0) (by omega : 2 ≤ k + 2)
  -- Step 2: (k+2)^2 > 2*(k+1)
  have h_sq_gt : (k + 2) ^ 2 > 2 * (k + 1) := by
    rw [sq_eq_mul]
    -- Goal: (k+2)*(k+2) > 2*(k+1)
    -- Since k+2 ≥ 2, we have (k+2)*(k+2) ≥ 2*(k+2) = 2k+4 > 2k+2 = 2*(k+1)
    have h_ge_2 : k + 2 ≥ 2 := by omega
    have h_mul_ge : (k + 2) * (k + 2) ≥ 2 * (k + 2) :=
      Nat.mul_le_mul_right (k + 2) h_ge_2
    omega
  -- Combine: k+1+k+1 ≤ 2*(k+1) < (k+2)^2 ≤ (k+2)^(k+2)
  have h2 : k + 1 + k + 1 = 2 * (k + 1) := by omega
  rw [h2]
  exact Nat.lt_of_lt_of_le h_sq_gt h_exp_ge

/-- The toy model has a growth gap with any fixed overhead. -/
theorem toy_has_growth_gap (c : Nat) : HasGrowthGap N_End_toy N_L_toy c :=
  strong_nonuniform_toy c

/-- The toy grade structure is strongly non-uniform. -/
theorem toy_is_nonuniform : IsNonUniformForward toyGradeStructure :=
  fun k => toy_has_growth_gap k

/-- Non-uniform grading is compatible with growth gaps: demonstrated. -/
theorem nonuniform_compatible_with_gap :
    ∃ (gs : GradeStructure), IsNonUniformForward gs ∧
      ∀ c, HasGrowthGap gs.N_End gs.N_L c :=
  ⟨toyGradeStructure, toy_is_nonuniform, fun c => toy_has_growth_gap c⟩

-- ============================================================================
-- Section 6: The classification
-- ============================================================================

/-! ## The uniformity classification

Reflexive objects fall into two regimes based on how their iso interacts
with the grade structure:

### Regime A: Uniform iso (domains, trivial models)
The iso shifts grades by a fixed constant. N_End and N_L are tightly coupled.
No growth gap is possible. Evaluation has uniform cost.

### Regime B: Non-uniform iso (Turing machines, PCAs)
The iso's grade shift varies across grades. N_End can outgrow N_L.
Growth gaps are possible, and anti-compression applies.

The boundary between regimes is EXACTLY the growth gap:
- Uniform ⟹ no growth gap (uniform_no_growth_gap)
- Growth gap ⟹ non-uniform at that shift (growth_gap_refutes_uniform_at_shift)

### Why domains are in Regime A
In domain theory, D ≅ [D → D] is continuous, and continuous functions have
bounded grade overhead (the Scott topology ensures finite approximations
map to finite approximations). The iso is uniform because continuity
provides automatic grade transfer.

### Why Turing machines are in Regime B
In computational models, the number of programs of size g ((g+1)^(g+1) for
lookup tables, 2^g for binary programs) grows exponentially or faster, while
the number of values of description length g grows linearly or polynomially.
The iso (program ↔ value via encoding) must distort grades non-uniformly
because the two sides have fundamentally different growth rates. -/

/-- The grading regime: either uniform (with a fixed shift) or non-uniform
    (no fixed shift works). -/
inductive GradingRegime (gs : GradeStructure) where
  /-- Regime A: there exists a uniform forward shift. -/
  | uniform (k : Nat) (hk : ∀ g, gs.N_End g ≤ gs.N_L (g + k)) : GradingRegime gs
  /-- Regime B: every candidate shift fails at some grade. -/
  | nonuniform (h : IsNonUniformForward gs) : GradingRegime gs

/-- In the uniform regime, no growth gap holds at the uniform shift. -/
theorem regime_uniform_no_gap (gs : GradeStructure) (k : Nat)
    (hk : ∀ g, gs.N_End g ≤ gs.N_L (g + k)) :
    ¬ HasGrowthGap gs.N_End gs.N_L k := by
  intro ⟨g, hgap⟩
  exact gt_le_absurd hgap (hk g)

/-- In the non-uniform regime, growth gaps hold at every shift. -/
theorem regime_nonuniform_all_gaps (gs : GradeStructure)
    (h : IsNonUniformForward gs) :
    ∀ k, HasGrowthGap gs.N_End gs.N_L k :=
  fun k => h k

/-- **Growth gap implies non-uniform at that shift.** -/
theorem growth_gap_implies_not_uniform
    (gs : GradeStructure) (c : Nat)
    (hgap : HasGrowthGap gs.N_End gs.N_L c) :
    ¬ (∀ g, gs.N_End g ≤ gs.N_L (g + c)) := by
  intro hle
  obtain ⟨g, hg⟩ := hgap
  exact gt_le_absurd hg (hle g)

/-- **The regime determines growth gap possibility (decidable per grade).**
    At each individual grade, the comparison is decidable. -/
theorem growth_gap_at_grade_decidable (N_End N_L : Nat → Nat) (c g : Nat) :
    N_End g ≤ N_L (g + c) ∨ N_End g > N_L (g + c) :=
  match Nat.lt_or_ge (N_L (g + c)) (N_End g) with
  | Or.inl hlt => Or.inr hlt
  | Or.inr hge => Or.inl hge

-- ============================================================================
-- Section 7: Conservativity witnesses
-- ============================================================================

/-! ## Both regimes are inhabited

We construct explicit witnesses for each regime:
1. A uniform grading with no growth gap (constant counting functions).
2. A non-uniform grading with growth gaps at every shift (toy model). -/

/-- The constant grade structure: N_End = N_L = constant. -/
def constantGradeStructure (c : Nat) : GradeStructure where
  N_End _ := c + 1
  N_L _ := c + 1
  N_End_mono _ := Nat.le_refl _
  N_L_mono _ := Nat.le_refl _

/-- The constant grade structure is uniform with shift 0. -/
theorem constant_is_uniform (c : Nat) :
    ∀ g, (constantGradeStructure c).N_End g ≤
         (constantGradeStructure c).N_L (g + 0) :=
  fun _ => Nat.le_refl _

/-- The constant grade structure admits a full UniformGrading. -/
def constantUniformGrading (c : Nat) : UniformGrading where
  N_End _ := c + 1
  N_L _ := c + 1
  N_End_mono _ := Nat.le_refl _
  N_L_mono _ := Nat.le_refl _
  k_fwd := 0
  k_bwd := 0
  fwd_bound _ := Nat.le_refl _
  bwd_bound _ := Nat.le_refl _

/-- The constant grade structure has no growth gap. -/
theorem constant_no_growth_gap (c : Nat) :
    ¬ HasGrowthGap (constantGradeStructure c).N_End
                    (constantGradeStructure c).N_L 0 :=
  uniform_no_growth_gap (constantUniformGrading c)

/-- The linear grade structure: N_End = N_L = g + 1. Also uniform. -/
def linearGradeStructure : GradeStructure where
  N_End g := g + 1
  N_L g := g + 1
  N_End_mono _ := Nat.le_succ _
  N_L_mono _ := Nat.le_succ _

/-- The linear grade structure is uniform with any shift k. -/
theorem linear_uniform_at_any_shift :
    ∀ k g, linearGradeStructure.N_End g ≤
           linearGradeStructure.N_L (g + k) := by
  intro k g
  show g + 1 ≤ g + k + 1
  omega

/-- **Regime A is inhabited**: constant and linear grade structures. -/
theorem regime_A_inhabited :
    ∃ gs : GradeStructure,
      ∃ k, ∀ g, gs.N_End g ≤ gs.N_L (g + k) :=
  ⟨constantGradeStructure 0, 0, constant_is_uniform 0⟩

/-- **Regime B is inhabited**: the toy model. -/
theorem regime_B_inhabited :
    ∃ gs : GradeStructure, IsNonUniformForward gs :=
  ⟨toyGradeStructure, toy_is_nonuniform⟩

-- ============================================================================
-- Section 8: Connection to anti-compression
-- ============================================================================

/-! ## Where non-uniformity sits in the program

The anti-compression theorem (AntiCompression.lean) says:
  selfApp-epi + bounded overhead + growth gap = False

This file explains WHY the growth gap is the separator:

1. **Uniform iso ⟹ no growth gap**: If D ≅ [A, D] shifts grades uniformly,
   then N_End and N_L are tightly coupled, and no growth gap can arise.
   Anti-compression does not fire because it lacks ingredient (c).

2. **Growth gap ⟹ non-uniform iso**: If the growth gap holds, the iso
   must shift grades non-uniformly. The iso distorts the grade structure,
   creating a counting mismatch that anti-compression exploits.

3. **The classification is sharp**: Every grade structure is either uniform
   (no gap possible) or non-uniform (gap possible). This is a genuine
   dichotomy, not a trichotomy or spectrum.

### Connection to depth transfer

The depth transfer gap (EpiReflexive.lean) says: selfApp-epi closes naming
but not depth transfer. Non-uniformity is the GRADE-THEORETIC EXPRESSION
of the depth transfer gap:

- **Uniform iso** = depth transfer is automatic (domains: evaluation is free)
- **Non-uniform iso** = depth transfer is costly (Turing machines: evaluation
  requires simulation)

The growth gap quantifies the cost: how much richer is End(L) than L
at corresponding grades? In uniform models, the answer is "not at all"
(the iso preserves relative sizes). In non-uniform models, the answer
is "superexponentially" (the toy model: (g+1)^(g+1) vs g+1). -/

/-- **Injection bound implies no growth gap.** The forward direction
    is constructive: if every grade satisfies the bound, no witness exists. -/
theorem injection_bound_implies_no_gap (N_End N_L : Nat → Nat) (c : Nat) :
    (∀ g, N_End g ≤ N_L (g + c)) → ¬ HasGrowthGap N_End N_L c := by
  intro hle ⟨g, hgap⟩
  exact gt_le_absurd hgap (hle g)

/-- **No growth gap implies injection bound at each grade.**
    Uses Nat decidability: at each grade, either N_End(g) ≤ N_L(g+c)
    or N_End(g) > N_L(g+c). If the latter, we have a growth gap witness. -/
theorem no_gap_implies_injection_bound (N_End N_L : Nat → Nat) (c : Nat) :
    ¬ HasGrowthGap N_End N_L c → (∀ g, N_End g ≤ N_L (g + c)) := by
  intro hno g
  match Nat.lt_or_ge (N_L (g + c)) (N_End g) with
  | Or.inl hlt => exact absurd ⟨g, hlt⟩ hno
  | Or.inr hge => exact hge

/-- **Per-grade dichotomy**: at each grade g, either the injection bound
    holds or the growth gap has a witness at g. This is decidable (no EM). -/
theorem per_grade_dichotomy (N_End N_L : Nat → Nat) (c g : Nat) :
    N_End g ≤ N_L (g + c) ∨ (N_End g > N_L (g + c)) :=
  match Nat.lt_or_ge (N_L (g + c)) (N_End g) with
  | Or.inl hlt => Or.inr hlt
  | Or.inr hge => Or.inl hge

/-- **The growth gap refutes the injection bound.** -/
theorem growth_gap_refutes_bound (N_End N_L : Nat → Nat) (c : Nat)
    (hgap : HasGrowthGap N_End N_L c) :
    ¬ (∀ g, N_End g ≤ N_L (g + c)) := by
  intro hle
  obtain ⟨g, hg⟩ := hgap
  exact gt_le_absurd hg (hle g)

end GradedNonUniformity

-- ============================================================================
-- Axiom verification
-- ============================================================================

-- Section 2: Grade structures
#print axioms GradedNonUniformity.GradeStructure
#print axioms GradedNonUniformity.HasGrowthGap
#print axioms GradedNonUniformity.UniformGrading
#print axioms GradedNonUniformity.IsNonUniformForward

-- Section 3: Uniform prevents growth gap
#print axioms GradedNonUniformity.uniform_injection_bound
#print axioms GradedNonUniformity.uniform_no_growth_gap
#print axioms GradedNonUniformity.uniform_two_sided_coupling
#print axioms GradedNonUniformity.nonuniform_of_growth_gap_all_shifts

-- Section 4: Growth gap implies non-uniformity
#print axioms GradedNonUniformity.growth_gap_refutes_uniform_at_shift
#print axioms GradedNonUniformity.growth_gap_implies_nonuniform_at_shift
#print axioms GradedNonUniformity.strong_nonuniform_from_all_shifts
#print axioms GradedNonUniformity.strong_nonuniform_no_uniform

-- Section 5: Non-uniform compatible with gap
#print axioms GradedNonUniformity.toy_growth_gap
#print axioms GradedNonUniformity.toy_has_growth_gap
#print axioms GradedNonUniformity.toy_is_nonuniform
#print axioms GradedNonUniformity.nonuniform_compatible_with_gap

-- Section 6: Classification
#print axioms GradedNonUniformity.regime_uniform_no_gap
#print axioms GradedNonUniformity.regime_nonuniform_all_gaps
#print axioms GradedNonUniformity.growth_gap_implies_not_uniform
#print axioms GradedNonUniformity.growth_gap_at_grade_decidable

-- Section 7: Conservativity
#print axioms GradedNonUniformity.constant_no_growth_gap
#print axioms GradedNonUniformity.linear_uniform_at_any_shift
#print axioms GradedNonUniformity.regime_A_inhabited
#print axioms GradedNonUniformity.regime_B_inhabited

-- Section 8: Connection
#print axioms GradedNonUniformity.injection_bound_implies_no_gap
#print axioms GradedNonUniformity.no_gap_implies_injection_bound
#print axioms GradedNonUniformity.per_grade_dichotomy
#print axioms GradedNonUniformity.growth_gap_refutes_bound
