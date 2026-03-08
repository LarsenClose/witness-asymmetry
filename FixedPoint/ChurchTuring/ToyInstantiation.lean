/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Toy Instantiation: Non-Vacuity of the Anti-Compression Theorem.

The anti-compression theorem (AntiCompression.lean) proves:
  injection bound + growth gap = False  (pure Nat arithmetic, pigeonhole).

The categorical wrapper (graded_anti_compression) derives:
  selfApp-epi + bounded overhead + growth gap = False
by extracting the injection bound from selfApp-epi + bounded overhead.

The Unit model (in AntiCompression.lean) shows the axioms WITHOUT the growth
gap are consistent. This file answers the complementary question:

  Is the growth gap achievable on concrete data?
  Does the anti-compression machinery fire on specific numbers?

## The toy language: lookup tables

Consider programs of "size" g that are lookup tables mapping inputs 0..g to
outputs 0..g. A size-g lookup table is a function Fin(g+1) -> Fin(g+1),
so there are (g+1)^(g+1) distinct programs of size exactly g.

The carrier L is graded by the natural numbers: grade of n is n.
So N_L(g) = g + 1 (elements 0, 1, ..., g).

The endomorphism count N_End(g) = (g+1)^(g+1) counts lookup tables of size g.
This grows superexponentially while N_L grows linearly. The growth gap:

  N_End(2) = 3^3 = 27 > 4 = N_L(3)

## Architecture

### Part 1: Counting functions and growth gap (Sections 1-3)
Concrete N_End_toy, N_L_toy with verified growth gap at multiple grades.

### Part 2: Anti-compression fires (Section 4)
The anti-compression schema (injection bound + growth gap = False) fires
on the concrete toy data, producing False from specific numbers.

### Part 3: Categorical conservativity (Sections 5-6)
The Unit model with trivial counting (N_End = N_L = 1) satisfies all
categorical axioms including selfApp-epi, with no growth gap. This shows
the axiom system is consistent without the growth gap.

### Part 4: Combined non-vacuity (Section 7)
The NonVacuityWitness packages concrete evidence that:
- The growth gap is achievable (lookup tables).
- The injection bound is achievable (Unit model with trivial counting).
- Their combination produces False (anti-compression fires).
- Therefore the anti-compression theorem is non-vacuous.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace ToyInstantiation

-- ============================================================================
-- Section 1: Nat arithmetic helper
-- ============================================================================

/-- If a > b and a <= b, then False. -/
private theorem gt_le_absurd {a b : Nat} (hgt : a > b) (hle : a ≤ b) : False :=
  Nat.lt_irrefl b (Nat.lt_of_lt_of_le hgt hle)

-- ============================================================================
-- Section 2: Concrete counting functions
-- ============================================================================

/-! ## The toy language counting functions

N_L(g) = g + 1: the number of naturals with grade <= g.
N_End(g) = (g+1)^(g+1): lookup tables of size g. -/

/-- Carrier counting: g + 1 elements have grade <= g. -/
def N_L_toy (g : Nat) : Nat := g + 1

/-- Endomorphism counting: (g+1)^(g+1) lookup tables of size g. -/
def N_End_toy (g : Nat) : Nat := (g + 1) ^ (g + 1)

/-- N_End_toy(0) = 1. One lookup table of size 0: the identity on {0}. -/
theorem N_End_toy_at_0 : N_End_toy 0 = 1 := by decide

/-- N_End_toy(1) = 4. Four lookup tables on {0,1}: {0->0,1->0}, {0->0,1->1},
    {0->1,1->0}, {0->1,1->1}. -/
theorem N_End_toy_at_1 : N_End_toy 1 = 4 := by decide

/-- N_End_toy(2) = 27 = 3^3. -/
theorem N_End_toy_at_2 : N_End_toy 2 = 27 := by decide

/-- N_End_toy(3) = 256 = 4^4. -/
theorem N_End_toy_at_3 : N_End_toy 3 = 256 := by decide

/-- N_L_toy(3) = 4. -/
theorem N_L_toy_at_3 : N_L_toy 3 = 4 := by decide

-- ============================================================================
-- Section 3: The growth gap
-- ============================================================================

/-! ## Growth gap: concrete verification

At grade g with overhead c, the growth gap is:
  N_End_toy(g) = (g+1)^(g+1) > g + 1 + c = N_L_toy(g + c)

This holds for all g >= 1 and any fixed c, since (g+1)^(g+1) grows
superexponentially while g + c + 1 grows linearly. -/

/-- Growth gap predicate (duplicated from AntiCompression.lean). -/
def HasGrowthGap (N_End N_L : Nat → Nat) (overhead : Nat) : Prop :=
  ∃ g, N_End g > N_L (g + overhead)

/-- The growth gap at grade 2 with overhead 1: 27 > 4. -/
theorem toy_growth_gap : N_End_toy 2 > N_L_toy (2 + 1) := by decide

/-- The toy model has a growth gap with overhead 1. -/
theorem toy_has_growth_gap : HasGrowthGap N_End_toy N_L_toy 1 :=
  ⟨2, toy_growth_gap⟩

/-- At grade 0: N_End_toy(0) = 1, N_L_toy(1) = 2. No gap (1 < 2). -/
theorem no_gap_g0_c1 : ¬ (N_End_toy 0 > N_L_toy (0 + 1)) := by decide

/-- At grade 1: N_End_toy(1) = 4, N_L_toy(2) = 3. Gap holds (4 > 3). -/
theorem gap_g1_c1 : N_End_toy 1 > N_L_toy (1 + 1) := by decide

/-- At grade 2 with overhead 5: 27 > 8. -/
theorem gap_g2_c5 : N_End_toy 2 > N_L_toy (2 + 5) := by decide

/-- At grade 2 with overhead 22: 27 > 25. Still holds. -/
theorem gap_g2_c22 : N_End_toy 2 > N_L_toy (2 + 22) := by decide

/-- At grade 2 with overhead 23: 27 > 26. Barely holds (gap = 1). -/
theorem gap_g2_c23 : N_End_toy 2 > N_L_toy (2 + 23) := by decide

/-- At grade 2 with overhead 24: 27 > 27 FAILS. The gap closes. -/
theorem no_gap_g2_c24 : ¬ (N_End_toy 2 > N_L_toy (2 + 24)) := by decide

/-- At grade 3 with overhead 100: 256 > 104. Plenty of room. -/
theorem gap_g3_c100 : N_End_toy 3 > N_L_toy (3 + 100) := by decide

/-- At grade 3 with overhead 251: 256 > 255. Gap = 1, still holds. -/
theorem gap_g3_c251 : N_End_toy 3 > N_L_toy (3 + 251) := by decide

/-- The growth gap holds at grades 1 through 5 with overhead 1. -/
theorem gap_grades_1_to_5 :
    N_End_toy 1 > N_L_toy (1 + 1) ∧
    N_End_toy 2 > N_L_toy (2 + 1) ∧
    N_End_toy 3 > N_L_toy (3 + 1) ∧
    N_End_toy 4 > N_L_toy (4 + 1) ∧
    N_End_toy 5 > N_L_toy (5 + 1) := by
  exact ⟨by decide, by decide, by decide,
         by decide, by decide⟩

-- ============================================================================
-- Section 4: Anti-compression fires on concrete data
-- ============================================================================

/-! ## The anti-compression schema fires

The schema combines an injection bound (from omega injectivity + bounded
overhead) with a growth gap, and derives False by pigeonhole. We show it
fires on the concrete toy counting functions. -/

/-- The anti-compression schema (duplicated from AntiCompression.lean). -/
structure AntiCompressionSchema where
  N_End : Nat → Nat
  N_L : Nat → Nat
  overhead : Nat
  injection_bound : ∀ g, N_End g ≤ N_L (g + overhead)
  growth_gap_witness : Nat
  growth_gap : N_End growth_gap_witness > N_L (growth_gap_witness + overhead)

/-- The schema is inconsistent: pigeonhole. -/
theorem anti_compression_false (s : AntiCompressionSchema) : False :=
  gt_le_absurd s.growth_gap (s.injection_bound s.growth_gap_witness)

/-- **Anti-compression fires on the toy data.**

    Given the toy counting functions and ANY injection bound with overhead 1,
    the anti-compression theorem produces False.

    N_End_toy(2) = 27, N_L_toy(3) = 4. The injection bound claims 27 <= 4,
    which is false. Combined with the growth gap 27 > 4, we get a
    pigeonhole contradiction. -/
theorem toy_schema_fires
    (h_inj : ∀ g, N_End_toy g ≤ N_L_toy (g + 1)) : False :=
  anti_compression_false {
    N_End := N_End_toy
    N_L := N_L_toy
    overhead := 1
    injection_bound := h_inj
    growth_gap_witness := 2
    growth_gap := toy_growth_gap
  }

/-- **Variant with overhead 0.** The growth gap at grade 1: 4 > 2. -/
theorem toy_schema_fires_overhead_0
    (h_inj : ∀ g, N_End_toy g ≤ N_L_toy (g + 0)) : False :=
  anti_compression_false {
    N_End := N_End_toy
    N_L := N_L_toy
    overhead := 0
    injection_bound := h_inj
    growth_gap_witness := 1
    growth_gap := by decide  -- 4 > 2
  }

/-- **Variant with large overhead.** Even overhead 23 does not save the
    injection bound: N_End_toy(2) = 27 > 26 = N_L_toy(25). -/
theorem toy_schema_fires_overhead_23
    (h_inj : ∀ g, N_End_toy g ≤ N_L_toy (g + 23)) : False :=
  anti_compression_false {
    N_End := N_End_toy
    N_L := N_L_toy
    overhead := 23
    injection_bound := h_inj
    growth_gap_witness := 2
    growth_gap := by decide  -- 27 > 26
  }

-- ============================================================================
-- Section 5: Categorical vocabulary (for the conservativity witness)
-- ============================================================================

/-! ## Categorical vocabulary, duplicated for standalone compilation. -/

universe v u

/-- Minimal monoidal closed category. -/
class ReflCat (C : Type u) where
  Hom : C → C → Type v
  cid : ∀ X, Hom X X
  ccomp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), ccomp (cid X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), ccomp f (cid Y) = f
  assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    ccomp (ccomp f g) h = ccomp f (ccomp g h)
  tensor : C → C → C
  wL : ∀ (A : C) {X Y}, Hom X Y → Hom (tensor A X) (tensor A Y)
  wL_id : ∀ (A X : C), wL A (cid X) = cid (tensor A X)
  wL_comp : ∀ (A : C) {X Y Z} (f : Hom X Y) (g : Hom Y Z),
    wL A (ccomp f g) = ccomp (wL A f) (wL A g)
  ihom : C → C → C
  cur : ∀ {A X Y}, Hom (tensor A X) Y → Hom X (ihom A Y)
  unc : ∀ {A X Y}, Hom X (ihom A Y) → Hom (tensor A X) Y
  cur_unc : ∀ {A X Y} (g : Hom X (ihom A Y)), cur (unc g) = g
  unc_cur : ∀ {A X Y} (f : Hom (tensor A X) Y), unc (cur f) = f
  unc_nat : ∀ {A X Y Z} (g : Hom X Y) (h : Hom Y (ihom A Z)),
    unc (ccomp g h) = ccomp (wL A g) (unc h)

open ReflCat

/-- Reflexive data: [A, L] ≅ L. -/
structure ReflData {C : Type u} [ReflCat.{v} C] (A L : C) where
  fwd : ReflCat.Hom (ihom A L) L
  bwd : ReflCat.Hom L (ihom A L)
  fwd_bwd : ccomp fwd bwd = cid (ihom A L)
  bwd_fwd : ccomp bwd fwd = cid L

/-- Self-application: A tensor L -> L. -/
def selfApp {C : Type u} [ReflCat.{v} C] {A L : C} (φ : ReflData A L) :
    ReflCat.Hom (tensor A L) L :=
  ccomp (wL A φ.bwd) (unc (cid (ihom A L)))

/-- Epimorphism: right-cancellation. -/
def IsEpi {C : Type u} [ReflCat.{v} C] {X Y : C} (e : ReflCat.Hom X Y) : Prop :=
  ∀ {Z : C} (f g : ReflCat.Hom Y Z), ccomp e f = ccomp e g → f = g

/-- Graded reflexive data: grades + counting + injection bound from epi. -/
structure GradedReflData {C : Type u} [ReflCat.{v} C] (A L : C)
    extends ReflData A L where
  sem_grade : ReflCat.Hom L L → Nat
  struct_grade_of_omega : ReflCat.Hom L L → Nat
  grade_overhead : Nat
  omega_grade_transfer : ∀ f, struct_grade_of_omega f ≤ sem_grade f + grade_overhead
  N_End : Nat → Nat
  N_L : Nat → Nat
  injection_bound_from_epi :
    IsEpi (selfApp toReflData) →
    ∀ g, N_End g ≤ N_L (g + grade_overhead)

-- ============================================================================
-- Section 6: Conservativity witness (Unit model, no growth gap)
-- ============================================================================

/-! ## The Unit model: selfApp-epi with no growth gap.

This is the conservativity witness from AntiCompression.lean, duplicated
here for standalone completeness. -/

instance : ReflCat.{0} Unit where
  Hom _ _ := Unit
  cid _ := ()
  ccomp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  tensor _ _ := ()
  wL _ _ := fun _ => ()
  wL_id _ _ := rfl
  wL_comp _ _ _ := fun _ _ => rfl
  ihom _ _ := ()
  cur := fun _ => ()
  unc := fun _ => ()
  cur_unc _ := rfl
  unc_cur _ := rfl
  unc_nat _ _ := rfl

/-- Trivial reflexive data. -/
private def unitReflData : ReflData (C := Unit) () () where
  fwd := ()
  bwd := ()
  fwd_bwd := rfl
  bwd_fwd := rfl

/-- selfApp is epi in the Unit model. -/
theorem selfApp_unit_epi : IsEpi (selfApp unitReflData) :=
  fun _ _ _ => rfl

/-- Trivial graded data: N_End = N_L = 1 at all grades. -/
private def trivialGradedData : GradedReflData (C := Unit) () () where
  fwd := ()
  bwd := ()
  fwd_bwd := rfl
  bwd_fwd := rfl
  sem_grade _ := 0
  struct_grade_of_omega _ := 0
  grade_overhead := 0
  omega_grade_transfer _ := Nat.le_refl 0
  N_End _ := 1
  N_L _ := 1
  injection_bound_from_epi _ _ := Nat.le_refl 1

/-- The trivial model has no growth gap. -/
theorem trivial_no_growth_gap :
    ¬ HasGrowthGap trivialGradedData.N_End trivialGradedData.N_L
      trivialGradedData.grade_overhead := by
  intro ⟨g, hgap⟩
  exact Nat.lt_irrefl 1 hgap

/-- **Conservativity**: selfApp-epi + graded data + no growth gap is consistent. -/
theorem conservativity_witness :
    ∃ (G : GradedReflData (C := Unit) () ()),
      IsEpi (selfApp G.toReflData) ∧
      ¬ HasGrowthGap G.N_End G.N_L G.grade_overhead :=
  ⟨trivialGradedData, fun _ _ _ => rfl, trivial_no_growth_gap⟩

-- ============================================================================
-- Section 7: Non-vacuity package
-- ============================================================================

/-! ## The non-vacuity argument

The anti-compression theorem says:
  injection_bound + growth_gap = False.

We demonstrate non-vacuity by showing:

1. **Growth gap is concretely achievable**: the lookup-table counting
   functions N_End_toy and N_L_toy have a growth gap at grade 2 with
   overhead 1 (27 > 4). The gap holds at every grade >= 1 and for any
   fixed overhead up to approximately (g+1)^(g+1) - g - 2.

2. **Anti-compression fires on concrete data**: toy_schema_fires shows
   that given these counting functions and any injection bound with
   overhead 1, anti_compression_false produces False.

3. **Each hypothesis is individually consistent**: the Unit model satisfies
   selfApp-epi + the injection bound (with trivial counting, where growth
   gap fails). So the injection bound alone is achievable.

4. **Their combination is what's impossible**: the growth gap says
   N_End(g) > N_L(g + c), while the injection bound says N_End(g) <= N_L(g + c).
   At the witness grade, these are directly contradictory.

The anti-compression theorem's power: any reflexive object whose endomorphism
algebra (counted by grade) grows faster than its carrier CANNOT simultaneously
have selfApp-epi and bounded omega overhead. -/

/-- The non-vacuity package. -/
structure NonVacuityWitness where
  /-- Concrete endomorphism counting function. -/
  N_End : Nat → Nat
  /-- Concrete carrier counting function. -/
  N_L : Nat → Nat
  /-- The omega overhead constant. -/
  overhead : Nat
  /-- Grade where the growth gap manifests. -/
  gap_grade : Nat
  /-- The growth gap. -/
  growth_gap : N_End gap_grade > N_L (gap_grade + overhead)
  /-- Anti-compression fires: injection bound + growth gap = False. -/
  schema_fires : (∀ g, N_End g ≤ N_L (g + overhead)) → False
  /-- Separately, selfApp-epi + injection bound is consistent (with
      different counting functions that have no growth gap). -/
  epi_consistent : ∃ (G : GradedReflData (C := Unit) () ()),
    IsEpi (selfApp G.toReflData) ∧
    ¬ HasGrowthGap G.N_End G.N_L G.grade_overhead

/-- **The non-vacuity witness**: concrete evidence that the anti-compression
    theorem fires on specific numbers. -/
def nonVacuityWitness : NonVacuityWitness where
  N_End := N_End_toy
  N_L := N_L_toy
  overhead := 1
  gap_grade := 2
  growth_gap := toy_growth_gap
  schema_fires := toy_schema_fires
  epi_consistent :=
    ⟨trivialGradedData, fun _ _ _ => rfl, trivial_no_growth_gap⟩

-- ============================================================================
-- Section 8: The growth gap as a separator
-- ============================================================================

/-! ## The growth gap classifies reflexive objects

The growth gap is a SEPARATOR between two regimes:

### Regime A: No growth gap (domains, trivial models)
N_End(g) <= N_L(g + c) for all g. The injection from End-slices to
L-slices fits. selfApp-epi and bounded overhead are consistent.
Example: the Unit model with N_End = N_L = 1.

In domain theory, D ~ [D -> D] gives End(D) ~ D -> D ~ D, so the
endomorphism algebra has the same cardinality as the carrier at every
grade. Evaluation is "free."

### Regime B: Growth gap holds (lookup tables, Turing machines)
N_End(g) > N_L(g + c) at some grade. The injection does not fit.
selfApp-epi and bounded overhead are INCONSISTENT with these counting
functions.
Example: N_End_toy = (g+1)^(g+1), N_L_toy = g + 1.

In any computational model where programs of bounded complexity can
express more distinct behaviors than there are values of bounded
description length, the growth gap holds. This is the natural state
of affairs for Turing machines, PCAs, and any sufficiently expressive
programming language.

### The boundary
The growth gap fails exactly when End(L) and L have "comparable"
cardinalities at corresponding grades. This happens when evaluation
has zero overhead (domains) or when the endomorphism algebra is
trivially small (Unit). It fails in computationally rich models where
the algebra of transformations is richer than the space of values. -/

/-- No growth gap iff injection bound is globally satisfiable. -/
theorem no_growth_gap_iff_injection_ok (N_End N_L : Nat → Nat) (overhead : Nat) :
    ¬ HasGrowthGap N_End N_L overhead ↔
    ∀ g, N_End g ≤ N_L (g + overhead) := by
  constructor
  · intro hno g
    match Nat.lt_or_ge (N_L (g + overhead)) (N_End g) with
    | Or.inl hlt => exact absurd ⟨g, hlt⟩ hno
    | Or.inr hge => exact hge
  · intro hle ⟨g, hgap⟩
    exact gt_le_absurd hgap (hle g)

/-- The toy counting functions are NOT in Regime A: the growth gap holds. -/
theorem toy_not_regime_A :
    ¬ (∀ g, N_End_toy g ≤ N_L_toy (g + 1)) := by
  intro h
  exact toy_schema_fires h

/-- The trivial counting IS in Regime A: no growth gap. -/
theorem trivial_is_regime_A :
    ∀ g, trivialGradedData.N_End g ≤ trivialGradedData.N_L (g + 0) :=
  fun _ => Nat.le_refl 1

end ToyInstantiation

-- ============================================================================
-- Axiom verification
-- ============================================================================

-- Core counting and gap
#print axioms ToyInstantiation.N_End_toy
#print axioms ToyInstantiation.N_L_toy
#print axioms ToyInstantiation.toy_growth_gap
#print axioms ToyInstantiation.toy_has_growth_gap

-- Growth gap at specific grades
#print axioms ToyInstantiation.gap_g1_c1
#print axioms ToyInstantiation.gap_g2_c22
#print axioms ToyInstantiation.gap_g2_c23
#print axioms ToyInstantiation.no_gap_g2_c24
#print axioms ToyInstantiation.gap_g3_c251
#print axioms ToyInstantiation.no_gap_g0_c1
#print axioms ToyInstantiation.gap_grades_1_to_5

-- Schema fires
#print axioms ToyInstantiation.anti_compression_false
#print axioms ToyInstantiation.toy_schema_fires
#print axioms ToyInstantiation.toy_schema_fires_overhead_0
#print axioms ToyInstantiation.toy_schema_fires_overhead_23

-- Categorical model
#print axioms ToyInstantiation.selfApp_unit_epi
#print axioms ToyInstantiation.trivial_no_growth_gap
#print axioms ToyInstantiation.conservativity_witness

-- Separator
#print axioms ToyInstantiation.no_growth_gap_iff_injection_ok
#print axioms ToyInstantiation.toy_not_regime_A
#print axioms ToyInstantiation.trivial_is_regime_A

-- The full witness
#print axioms ToyInstantiation.nonVacuityWitness
