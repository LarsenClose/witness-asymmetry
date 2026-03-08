/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Omega Algebra: algebraic properties of the Y combinator on End(L).

This file explores what the fixed-point equation constrains about omega
as an operator on the endomorphism monoid End(L) of a reflexive object.
The motivation: can purely categorical properties of omega (injectivity,
uniqueness, interaction with composition) serve as substitutes for
external adequacy conditions (Godel numberings)?

## Main results

### Section 1: Basic algebraic properties
- `omega_id`: omega of the identity is the quine.
- `omega_id_fixed_point`: the quine's fixed-point equation.
- `omega_composition_relation`: what omega(f ≫ g) actually equals.
- `omega_of_omega`: the double-omega equation.

### Section 2: Fixed-point equation consequences
- `omega_determines_post_selfApp`: omega equality implies post-selfApp equality.
- `selfApp_epi_implies_f_eq`: if selfApp is epi, omega detects distinct f's.

### Section 3: Omega injectivity
- `fwd_mono`: fwd is a monomorphism (section of an iso).
- `cur_injective`: cur is injective (bijection).
- `omega_injective_iff_selfApp_cancels_endo`: omega injectivity reduces
  exactly to selfApp being right-cancellable on End(L).
- `omega_injective_of_selfApp_epi`: conditional injectivity result.

### Section 4: Omega as unique section
- `omega_is_solution`: omega(f) solves wL(?) ≫ selfApp = selfApp ≫ f.
- `solution_unique`: omega(f) is the UNIQUE solution.

### Section 5: Complexity class closure
- `ComplexityClass`: predicate closed under id and composition.
- `omega_closed_contains_quine`: omega-closed class with id contains quine.
- `omega_closed_iterate`: omega-closed classes contain all finite iterates.

### Section 6: Summary theorem
- `omega_algebraic_summary`: the three pillars (existence, uniqueness, reduction).

### Section 7: Conservativity
Trivial model on Unit at axiom level ∅.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

universe v u

namespace OmegaAlg

-- ============================================================
-- Section 0: Axiom system (duplicated from ConstructiveOmega.lean)
-- ============================================================

/-- Minimal categorical vocabulary: a category with tensor product,
    internal hom, and curry/uncurry adjunction. No Mathlib dependency. -/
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

variable {C : Type u} [ReflCat.{v} C]
open ReflCat

/-- Reflexive data: an isomorphism [A, L] ≅ L. -/
structure ReflData (A L : C) where
  fwd : ReflCat.Hom (ihom A L) L
  bwd : ReflCat.Hom L (ihom A L)
  fwd_bwd : ccomp fwd bwd = cid (ihom A L)
  bwd_fwd : ccomp bwd fwd = cid L

/-- Self-application: A ⊗ L → L. -/
def selfApp {A L : C} (φ : ReflData A L) : ReflCat.Hom (tensor A L) L :=
  ccomp (wL A φ.bwd) (unc (cid (ihom A L)))

/-- Reflexive currying: (A ⊗ X → L) → (X → L). -/
def reflexiveCurry {A L X : C} (φ : ReflData A L)
    (f : ReflCat.Hom (tensor A X) L) : ReflCat.Hom X L :=
  ccomp (cur f) φ.fwd

/-- The omega map (categorical Y combinator): End(L) → End(L). -/
def omega {A L : C} (φ : ReflData A L) (f : ReflCat.Hom L L) :
    ReflCat.Hom L L :=
  reflexiveCurry φ (ccomp (selfApp φ) f)

-- ============================================================
-- Helper lemmas
-- ============================================================

/-- Evaluation equation: wL(cur(f)) ≫ unc(id) = f. -/
private theorem eval_eq {A X Y : C} (f : ReflCat.Hom (tensor A X) Y) :
    ccomp (wL A (cur f)) (unc (cid (ihom A Y))) = f := by
  rw [← unc_nat, comp_id, unc_cur]

/-- φ.fwd ≫ φ.bwd cancels inside wL. -/
private theorem wL_fwd_bwd {A L : C} (φ : ReflData A L) :
    ccomp (wL A φ.fwd) (wL A φ.bwd) = cid (tensor A (ihom A L)) := by
  rw [← wL_comp, φ.fwd_bwd, wL_id]

/-- The fixed-point equation. -/
theorem omega_fixed_point {A L : C} (φ : ReflData A L)
    (f : ReflCat.Hom L L) :
    ccomp (wL A (omega φ f)) (selfApp φ) = ccomp (selfApp φ) f := by
  unfold omega reflexiveCurry selfApp
  rw [wL_comp, assoc, ← assoc (wL A φ.fwd), wL_fwd_bwd, id_comp, eval_eq]

/-- `wL(g) ≫ unc(id) = unc(g)` for `g : X → [A, Y]`. -/
private theorem wL_unc_id {A X Y : C} (g : ReflCat.Hom X (ihom A Y)) :
    ccomp (wL A g) (unc (cid (ihom A Y))) = unc g := by
  rw [← unc_nat, comp_id]

/-- unc is injective: if unc(f) = unc(g) then f = g. -/
theorem unc_injective {A X Y : C}
    (f g : ReflCat.Hom X (ihom A Y)) (h : unc f = unc g) : f = g := by
  have : cur (unc f) = cur (unc g) := by rw [h]
  rwa [cur_unc, cur_unc] at this

-- ============================================================
-- Section 1: Omega's basic algebraic properties
-- ============================================================

namespace OmegaAlgebra

/-! ## 1.1 Omega of the identity: the quine -/

/-- `omega(id)` is the quine: `reflexiveCurry(selfApp)`. -/
theorem omega_id {A L : C} (φ : ReflData A L) :
    omega φ (cid L) = reflexiveCurry φ (selfApp φ) := by
  unfold omega
  rw [comp_id]

/-- The quine's fixed-point equation: `wL(omega(id)) ≫ selfApp = selfApp`. -/
theorem omega_id_fixed_point {A L : C} (φ : ReflData A L) :
    ccomp (wL A (omega φ (cid L))) (selfApp φ) = selfApp φ := by
  rw [omega_fixed_point, comp_id]

/-! ## 1.2 Omega and composition -/

/-- What `omega(f ≫ g)` actually equals: `reflexiveCurry(selfApp ≫ f ≫ g)`.
    omega applies f ≫ g AFTER selfApp, which differs structurally from
    applying f after selfApp then g after the result. -/
theorem omega_composition_relation {A L : C} (φ : ReflData A L)
    (f g : ReflCat.Hom L L) :
    omega φ (ccomp f g) = reflexiveCurry φ (ccomp (ccomp (selfApp φ) f) g) := by
  unfold omega
  rw [assoc]

/-- What `omega(f) ≫ omega(g)` equals explicitly. -/
theorem omega_comp_expansion {A L : C} (φ : ReflData A L)
    (f g : ReflCat.Hom L L) :
    ccomp (omega φ f) (omega φ g) =
    ccomp (ccomp (cur (ccomp (selfApp φ) f)) φ.fwd)
          (ccomp (cur (ccomp (selfApp φ) g)) φ.fwd) := by
  rfl

/-- Omega distributes over composition on the LEFT via associativity. -/
theorem omega_left_assoc {A L : C} (φ : ReflData A L)
    (f g : ReflCat.Hom L L) :
    omega φ (ccomp f g) =
    ccomp (cur (ccomp (ccomp (selfApp φ) f) g)) φ.fwd := by
  unfold omega reflexiveCurry
  rw [assoc]

/-! ## 1.3 Omega of omega: the double fixed point -/

/-- `omega(omega(f))` unfolds to `reflexiveCurry(selfApp ≫ omega(f))`. -/
theorem omega_of_omega {A L : C} (φ : ReflData A L)
    (f : ReflCat.Hom L L) :
    omega φ (omega φ f) = reflexiveCurry φ (ccomp (selfApp φ) (omega φ f)) := by
  rfl

/-- The double fixed-point equation. -/
theorem omega_of_omega_fixed_point {A L : C} (φ : ReflData A L)
    (f : ReflCat.Hom L L) :
    ccomp (wL A (omega φ (omega φ f))) (selfApp φ) =
    ccomp (selfApp φ) (omega φ f) :=
  omega_fixed_point φ (omega φ f)

/-- The double fixed-point equation can be expanded using the inner
    fixed-point equation. LHS = selfApp ≫ omega(f) and
    wL(omega(f)) ≫ selfApp = selfApp ≫ f, so
    LHS = wL(omega(f)) ≫ selfApp ≫ f... but wait, these are composed
    differently. What we CAN show is that the two layers cascade:
    wL(omega(omega(f))) ≫ selfApp = selfApp ≫ omega(f), and
    separately wL(omega(f)) ≫ selfApp = selfApp ≫ f. -/
theorem omega_cascade_pair {A L : C} (φ : ReflData A L)
    (f : ReflCat.Hom L L) :
    (ccomp (wL A (omega φ (omega φ f))) (selfApp φ) =
     ccomp (selfApp φ) (omega φ f)) ∧
    (ccomp (wL A (omega φ f)) (selfApp φ) =
     ccomp (selfApp φ) f) :=
  ⟨omega_fixed_point φ (omega φ f), omega_fixed_point φ f⟩

-- ============================================================
-- Section 2: The fixed-point equation's consequences
-- ============================================================

/-! ## 2.1 What the fixed-point equation constrains -/

/-- An "epimorphism" in our setting: right-cancellation for post-composition. -/
def IsEpi {X Y : C} (e : ReflCat.Hom X Y) : Prop :=
  ∀ {Z : C} (f g : ReflCat.Hom Y Z), ccomp e f = ccomp e g → f = g

/-- The fixed-point equation constrains omega(f) through selfApp: if
    omega(f) = omega(g) then selfApp ≫ f = selfApp ≫ g.
    This is the "purely categorical" content of omega equality. -/
theorem omega_determines_post_selfApp {A L : C} (φ : ReflData A L)
    (f g : ReflCat.Hom L L) (heq : omega φ f = omega φ g) :
    ccomp (selfApp φ) f = ccomp (selfApp φ) g := by
  have h1 := omega_fixed_point φ f
  have h2 := omega_fixed_point φ g
  -- h1 : wL(omega(f)) ≫ selfApp = selfApp ≫ f
  -- h2 : wL(omega(g)) ≫ selfApp = selfApp ≫ g
  -- Since omega(f) = omega(g), the LHS of h1 and h2 are equal
  rw [← h1, ← h2, heq]

/-- Conversely, if f and g agree after selfApp, then their omegas agree
    after wL and selfApp. -/
theorem post_selfApp_determines_wL_omega {A L : C} (φ : ReflData A L)
    (f g : ReflCat.Hom L L) (h : ccomp (selfApp φ) f = ccomp (selfApp φ) g) :
    ccomp (wL A (omega φ f)) (selfApp φ) =
    ccomp (wL A (omega φ g)) (selfApp φ) := by
  rw [omega_fixed_point, omega_fixed_point, h]

/-- If selfApp is an epimorphism, omega detects distinct f's:
    omega(f) = omega(g) implies f = g. -/
theorem selfApp_epi_implies_f_eq {A L : C} (φ : ReflData A L)
    (h_epi : IsEpi (selfApp φ))
    (f g : ReflCat.Hom L L) (heq : omega φ f = omega φ g) : f = g :=
  h_epi f g (omega_determines_post_selfApp φ f g heq)

-- ============================================================
-- Section 3: Omega injectivity — the key structural question
-- ============================================================

/-! ## 3.1 fwd is a monomorphism -/

/-- fwd is a monomorphism because it is a section of bwd. -/
theorem fwd_mono {A L : C} (φ : ReflData A L)
    {X : C} (h k : ReflCat.Hom X (ihom A L))
    (eq : ccomp h φ.fwd = ccomp k φ.fwd) : h = k := by
  have : ccomp (ccomp h φ.fwd) φ.bwd = ccomp (ccomp k φ.fwd) φ.bwd := by rw [eq]
  rw [assoc, assoc, φ.fwd_bwd, comp_id, comp_id] at this
  exact this

/-! ## 3.2 cur is injective -/

/-- cur is injective: if cur(f) = cur(g) then f = g. -/
theorem cur_injective {A X Y : C}
    (f g : ReflCat.Hom (tensor A X) Y) (h : cur f = cur g) : f = g := by
  have : unc (cur f) = unc (cur g) := by rw [h]
  rwa [unc_cur, unc_cur] at this

/-! ## 3.3 The reduction: omega injectivity ↔ selfApp epi on End(L)

omega φ f = omega φ g
  ⟹  cur(selfApp ≫ f) ≫ fwd = cur(selfApp ≫ g) ≫ fwd    [by definition]
  ⟹  cur(selfApp ≫ f) = cur(selfApp ≫ g)                 [fwd is mono]
  ⟹  selfApp ≫ f = selfApp ≫ g                           [cur is injective]
  ⟹  f = g                                                [IF selfApp is epi]

So omega injectivity reduces EXACTLY to selfApp being an epimorphism on End(L). -/

/-- From omega equality, extract post-selfApp equality using only
    fwd being mono and cur being injective. -/
theorem omega_eq_implies_post_selfApp_eq {A L : C} (φ : ReflData A L)
    (f g : ReflCat.Hom L L) (h : omega φ f = omega φ g) :
    ccomp (selfApp φ) f = ccomp (selfApp φ) g := by
  have h_cur_eq : cur (ccomp (selfApp φ) f) = cur (ccomp (selfApp φ) g) :=
    fwd_mono φ _ _ h
  exact cur_injective _ _ h_cur_eq

/-- Forward: omega injectivity implies selfApp is right-cancellable on End(L). -/
theorem omega_injective_implies_selfApp_cancels {A L : C} (φ : ReflData A L)
    (h_inj : ∀ f g : ReflCat.Hom L L, omega φ f = omega φ g → f = g) :
    ∀ f g : ReflCat.Hom L L, ccomp (selfApp φ) f = ccomp (selfApp φ) g → f = g := by
  intro f g h_eq
  apply h_inj
  -- Need: omega φ f = omega φ g
  -- omega φ f = ccomp (cur (ccomp (selfApp φ) f)) φ.fwd
  -- omega φ g = ccomp (cur (ccomp (selfApp φ) g)) φ.fwd
  -- Since selfApp ≫ f = selfApp ≫ g:
  show ccomp (cur (ccomp (selfApp φ) f)) φ.fwd =
       ccomp (cur (ccomp (selfApp φ) g)) φ.fwd
  rw [h_eq]

/-- Backward: selfApp right-cancellable on End(L) implies omega is injective. -/
theorem omega_injective_of_selfApp_cancels {A L : C} (φ : ReflData A L)
    (h_cancel : ∀ f g : ReflCat.Hom L L,
      ccomp (selfApp φ) f = ccomp (selfApp φ) g → f = g) :
    ∀ f g : ReflCat.Hom L L, omega φ f = omega φ g → f = g := by
  intro f g h
  exact h_cancel f g (omega_eq_implies_post_selfApp_eq φ f g h)

/-- The biconditional: omega injectivity on End(L) ↔ selfApp cancellation on End(L). -/
theorem omega_injective_iff_selfApp_cancels_endo {A L : C} (φ : ReflData A L) :
    (∀ f g : ReflCat.Hom L L, omega φ f = omega φ g → f = g) ↔
    (∀ f g : ReflCat.Hom L L,
      ccomp (selfApp φ) f = ccomp (selfApp φ) g → f = g) :=
  ⟨omega_injective_implies_selfApp_cancels φ,
   omega_injective_of_selfApp_cancels φ⟩

/-- If selfApp is a full epimorphism (right-cancellable against ALL targets),
    then omega is injective. This is the stronger hypothesis. -/
theorem omega_injective_of_selfApp_epi {A L : C} (φ : ReflData A L)
    (h_epi : IsEpi (selfApp φ)) :
    ∀ f g : ReflCat.Hom L L, omega φ f = omega φ g → f = g := by
  intro f g h
  exact h_epi f g (omega_eq_implies_post_selfApp_eq φ f g h)

-- ============================================================
-- Section 4: Omega as a unique section of selfApp
-- ============================================================

/-! ## 4.1 Omega provides solutions -/

/-- omega(f) solves the equation `wL(h) ≫ selfApp = selfApp ≫ f`. -/
theorem omega_is_solution {A L : C} (φ : ReflData A L)
    (f : ReflCat.Hom L L) :
    ∃ h : ReflCat.Hom L L,
      ccomp (wL A h) (selfApp φ) = ccomp (selfApp φ) f :=
  ⟨omega φ f, omega_fixed_point φ f⟩

/-! ## 4.2 Uniqueness of the solution

omega(f) is the UNIQUE h satisfying `wL(h) ≫ selfApp = selfApp ≫ f`.

Proof: From `wL(h) ≫ selfApp = selfApp ≫ f`:
  wL(h) ≫ wL(bwd) ≫ unc(id) = wL(bwd) ≫ unc(id) ≫ f
  wL(h ≫ bwd) ≫ unc(id) = selfApp ≫ f
  unc(h ≫ bwd) = selfApp ≫ f                         [by wL_unc_id]
  h ≫ bwd = cur(selfApp ≫ f)                          [by unc injective + unc_cur]
  h = (h ≫ bwd) ≫ fwd = cur(selfApp ≫ f) ≫ fwd = omega(f)  [by iso] -/

/-- The uniqueness theorem: if `wL(h) ≫ selfApp = selfApp ≫ f`, then `h = omega(f)`. -/
theorem solution_unique {A L : C} (φ : ReflData A L)
    (f h : ReflCat.Hom L L)
    (hyp : ccomp (wL A h) (selfApp φ) = ccomp (selfApp φ) f) :
    h = omega φ f := by
  -- Step 1: h = (h ≫ bwd) ≫ fwd via iso
  have h_decomp : h = ccomp (ccomp h φ.bwd) φ.fwd := by
    rw [assoc, φ.bwd_fwd, comp_id]
  -- Step 2: show h ≫ bwd = cur(selfApp ≫ f) via unc injectivity
  have key : ccomp h φ.bwd = cur (ccomp (selfApp φ) f) := by
    apply unc_injective
    rw [unc_cur]
    -- Need: unc(h ≫ bwd) = selfApp ≫ f
    -- unc(h ≫ bwd) = wL(h ≫ bwd) ≫ unc(id)  [by unc_nat + comp_id, backwards]
    --             = wL(h) ≫ wL(bwd) ≫ unc(id)  [by wL_comp]
    --             = wL(h) ≫ selfApp              [by defn of selfApp]
    --             = selfApp ≫ f                   [by hyp]
    rw [← wL_unc_id (ccomp h φ.bwd), wL_comp, assoc]
    exact hyp
  -- Step 3: combine
  -- h = (h ≫ bwd) ≫ fwd = cur(selfApp ≫ f) ≫ fwd = omega φ f
  calc h = ccomp (ccomp h φ.bwd) φ.fwd := h_decomp
    _ = ccomp (cur (ccomp (selfApp φ) f)) φ.fwd := by rw [key]
    _ = omega φ f := rfl

/-- omega(f) is the UNIQUE solution to `wL(?) ≫ selfApp = selfApp ≫ f`. -/
theorem omega_unique_solution {A L : C} (φ : ReflData A L)
    (f : ReflCat.Hom L L) :
    ∀ h : ReflCat.Hom L L,
      ccomp (wL A h) (selfApp φ) = ccomp (selfApp φ) f →
      h = omega φ f :=
  fun h hyp => solution_unique φ f h hyp

/-- Corollary: two solutions to the same equation are equal. -/
theorem solutions_equal {A L : C} (φ : ReflData A L)
    (f h₁ h₂ : ReflCat.Hom L L)
    (eq₁ : ccomp (wL A h₁) (selfApp φ) = ccomp (selfApp φ) f)
    (eq₂ : ccomp (wL A h₂) (selfApp φ) = ccomp (selfApp φ) f) :
    h₁ = h₂ := by
  rw [solution_unique φ f h₁ eq₁, solution_unique φ f h₂ eq₂]

/-- Existence-and-uniqueness: for each f, there is exactly one solution. -/
theorem omega_existence_uniqueness {A L : C} (φ : ReflData A L)
    (f : ReflCat.Hom L L) :
    (∃ h : ReflCat.Hom L L,
      ccomp (wL A h) (selfApp φ) = ccomp (selfApp φ) f) ∧
    (∀ h₁ h₂ : ReflCat.Hom L L,
      ccomp (wL A h₁) (selfApp φ) = ccomp (selfApp φ) f →
      ccomp (wL A h₂) (selfApp φ) = ccomp (selfApp φ) f →
      h₁ = h₂) :=
  ⟨omega_is_solution φ f, solutions_equal φ f⟩

-- ============================================================
-- Section 5: Complexity class closure
-- ============================================================

/-- A complexity class is a predicate on endomorphisms closed under
    identity and composition. These are the sub-monoids of End(L). -/
structure ComplexityClass {L : C} (P : ReflCat.Hom L L → Prop) : Prop where
  contains_id : P (cid L)
  closed_comp : ∀ f g, P f → P g → P (ccomp f g)

/-- A complexity class is omega-closed if P(f) implies P(omega(f)). -/
def OmegaClosed {A L : C} (φ : ReflData A L)
    (P : ReflCat.Hom L L → Prop) : Prop :=
  ∀ f, P f → P (omega φ f)

/-- An omega-closed complexity class containing id contains the quine. -/
theorem omega_closed_contains_quine {A L : C} (φ : ReflData A L)
    {P : ReflCat.Hom L L → Prop}
    (hcc : ComplexityClass P) (hoc : OmegaClosed φ P) :
    P (omega φ (cid L)) :=
  hoc (cid L) hcc.contains_id

/-- An omega-closed complexity class is closed under finite omega iteration.
    We define iteration manually since we have no imports. -/
private def iterOmega {A L : C} (φ : ReflData A L) :
    Nat → ReflCat.Hom L L → ReflCat.Hom L L
  | 0, f => f
  | n + 1, f => omega φ (iterOmega φ n f)

/-- omega-closure propagates through finite iteration. -/
theorem omega_closed_iterate {A L : C} (φ : ReflData A L)
    {P : ReflCat.Hom L L → Prop}
    (hoc : OmegaClosed φ P)
    (f : ReflCat.Hom L L) (hf : P f) :
    ∀ n : Nat, P (iterOmega φ n f)
  | 0 => hf
  | n + 1 => hoc _ (omega_closed_iterate φ hoc f hf n)

/-- An omega-closed complexity class closed under composition contains
    omega(f) ≫ g for any f, g in the class. -/
theorem omega_closed_comp {A L : C} (φ : ReflData A L)
    {P : ReflCat.Hom L L → Prop}
    (hcc : ComplexityClass P) (hoc : OmegaClosed φ P)
    (f g : ReflCat.Hom L L) (hf : P f) (hg : P g) :
    P (ccomp (omega φ f) g) :=
  hcc.closed_comp _ _ (hoc f hf) hg

/-! ## The omega orbit -/

/-- The omega orbit of a morphism f: {iterOmega^n(f) | n ∈ ℕ}. -/
def omegaOrbit {A L : C} (φ : ReflData A L) (f : ReflCat.Hom L L) :
    ReflCat.Hom L L → Prop :=
  fun g => ∃ n : Nat, iterOmega φ n f = g

/-- The omega orbit of any f is omega-closed. -/
theorem omegaOrbit_omega_closed {A L : C} (φ : ReflData A L)
    (f : ReflCat.Hom L L) :
    OmegaClosed φ (omegaOrbit φ f) := by
  intro g ⟨n, hn⟩
  exact ⟨n + 1, by unfold iterOmega; rw [hn]⟩

/-- Each element of the quine orbit satisfies its own fixed-point equation. -/
theorem quine_orbit_chain {A L : C} (φ : ReflData A L) (n : Nat) :
    ccomp (wL A (iterOmega φ (n + 1) (cid L)))
          (selfApp φ) =
    ccomp (selfApp φ) (iterOmega φ n (cid L)) := by
  -- iterOmega φ (n+1) f = omega φ (iterOmega φ n f) by definition
  show ccomp (wL A (omega φ (iterOmega φ n (cid L)))) (selfApp φ) =
       ccomp (selfApp φ) (iterOmega φ n (cid L))
  exact omega_fixed_point φ _

-- ============================================================
-- Section 6: Summary theorem
-- ============================================================

/-- **The three pillars of omega's algebra.**
    1. Omega solves the fixed-point equation (existence)
    2. Omega is the unique solution (characterization)
    3. Omega injectivity reduces to selfApp cancellation on End(L) (reduction) -/
theorem omega_algebraic_summary {A L : C} (φ : ReflData A L)
    (f : ReflCat.Hom L L) :
    -- Pillar 1: Existence
    (ccomp (wL A (omega φ f)) (selfApp φ) = ccomp (selfApp φ) f) ∧
    -- Pillar 2: Uniqueness
    (∀ h, ccomp (wL A h) (selfApp φ) = ccomp (selfApp φ) f → h = omega φ f) ∧
    -- Pillar 3: Reduction
    ((∀ g₁ g₂ : ReflCat.Hom L L, omega φ g₁ = omega φ g₂ → g₁ = g₂) ↔
     (∀ g₁ g₂ : ReflCat.Hom L L,
       ccomp (selfApp φ) g₁ = ccomp (selfApp φ) g₂ → g₁ = g₂)) :=
  ⟨omega_fixed_point φ f,
   fun h hyp => solution_unique φ f h hyp,
   omega_injective_iff_selfApp_cancels_endo φ⟩

-- ============================================================
-- Section 7: Conservativity — trivial model on Unit
-- ============================================================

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

/-- The trivial reflexive data on Unit. -/
private def unitReflData : ReflData (C := Unit) () () where
  fwd := ()
  bwd := ()
  fwd_bwd := rfl
  bwd_fwd := rfl

/-- In the trivial model, omega is trivial. -/
theorem omega_trivial : omega unitReflData () = () := rfl

/-- In the trivial model, selfApp is epi (all morphisms are equal). -/
theorem selfApp_trivial_epi : IsEpi (selfApp unitReflData) :=
  fun _ _ _ => rfl

/-- In the trivial model, omega is injective (trivially). -/
theorem omega_trivial_injective :
    ∀ f g : ReflCat.Hom (C := Unit) () (),
      omega unitReflData f = omega unitReflData g → f = g :=
  fun _ _ _ => rfl

/-- Combined satisfiability: the axiom system + all results hold in Unit. -/
theorem trivial_model_satisfiable :
    (∃ (_ : ReflCat.{0} Unit), True) ∧
    (∃ φ : ReflData (C := Unit) () (),
      -- Existence
      (ccomp (wL () (omega φ (cid ()))) (selfApp φ) =
       ccomp (selfApp φ) (cid ())) ∧
      -- Uniqueness
      (∀ h, ccomp (wL () h) (selfApp φ) = ccomp (selfApp φ) (cid ()) →
        h = omega φ (cid ())) ∧
      -- Injectivity
      (∀ f g : ReflCat.Hom () (),
        omega φ f = omega φ g → f = g)) :=
  ⟨⟨inferInstance, trivial⟩,
   ⟨unitReflData,
    omega_fixed_point unitReflData (cid ()),
    fun h hyp => solution_unique unitReflData (cid ()) h hyp,
    fun _ _ _ => rfl⟩⟩

end OmegaAlgebra

end OmegaAlg

-- ============================================================
-- Section 8: Axiom verification
-- ============================================================

-- Core definitions
#print axioms OmegaAlg.selfApp
#print axioms OmegaAlg.reflexiveCurry
#print axioms OmegaAlg.omega
#print axioms OmegaAlg.omega_fixed_point

-- Section 1: Basic algebraic properties
#print axioms OmegaAlg.OmegaAlgebra.omega_id
#print axioms OmegaAlg.OmegaAlgebra.omega_id_fixed_point
#print axioms OmegaAlg.OmegaAlgebra.omega_composition_relation
#print axioms OmegaAlg.OmegaAlgebra.omega_comp_expansion
#print axioms OmegaAlg.OmegaAlgebra.omega_left_assoc
#print axioms OmegaAlg.OmegaAlgebra.omega_of_omega
#print axioms OmegaAlg.OmegaAlgebra.omega_of_omega_fixed_point
#print axioms OmegaAlg.OmegaAlgebra.omega_cascade_pair

-- Section 2: Fixed-point equation consequences
#print axioms OmegaAlg.OmegaAlgebra.omega_determines_post_selfApp
#print axioms OmegaAlg.OmegaAlgebra.post_selfApp_determines_wL_omega
#print axioms OmegaAlg.OmegaAlgebra.selfApp_epi_implies_f_eq

-- Section 3: Omega injectivity
#print axioms OmegaAlg.OmegaAlgebra.fwd_mono
#print axioms OmegaAlg.OmegaAlgebra.cur_injective
#print axioms OmegaAlg.unc_injective
#print axioms OmegaAlg.OmegaAlgebra.omega_eq_implies_post_selfApp_eq
#print axioms OmegaAlg.OmegaAlgebra.omega_injective_implies_selfApp_cancels
#print axioms OmegaAlg.OmegaAlgebra.omega_injective_of_selfApp_cancels
#print axioms OmegaAlg.OmegaAlgebra.omega_injective_iff_selfApp_cancels_endo
#print axioms OmegaAlg.OmegaAlgebra.omega_injective_of_selfApp_epi

-- Section 4: Omega as unique section
#print axioms OmegaAlg.OmegaAlgebra.omega_is_solution
#print axioms OmegaAlg.OmegaAlgebra.solution_unique
#print axioms OmegaAlg.OmegaAlgebra.omega_unique_solution
#print axioms OmegaAlg.OmegaAlgebra.solutions_equal
#print axioms OmegaAlg.OmegaAlgebra.omega_existence_uniqueness

-- Section 5: Complexity classes
#print axioms OmegaAlg.OmegaAlgebra.omega_closed_contains_quine
#print axioms OmegaAlg.OmegaAlgebra.omega_closed_iterate
#print axioms OmegaAlg.OmegaAlgebra.omega_closed_comp
#print axioms OmegaAlg.OmegaAlgebra.omegaOrbit_omega_closed
#print axioms OmegaAlg.OmegaAlgebra.quine_orbit_chain

-- Section 6: Summary
#print axioms OmegaAlg.OmegaAlgebra.omega_algebraic_summary

-- Section 7: Conservativity
#print axioms OmegaAlg.OmegaAlgebra.omega_trivial
#print axioms OmegaAlg.OmegaAlgebra.selfApp_trivial_epi
#print axioms OmegaAlg.OmegaAlgebra.omega_trivial_injective
#print axioms OmegaAlg.OmegaAlgebra.trivial_model_satisfiable
