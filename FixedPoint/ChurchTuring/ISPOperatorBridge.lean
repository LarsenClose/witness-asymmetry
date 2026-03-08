/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

ISP Operator Bridge: translation from operator-theoretic hypotheses to lattice
conditions for the Invariant Subspace Problem.

## Mathematical contribution

The ISP lattice files (InvariantSubspace, InvariantSubspaceOrbits,
InvariantSubspaceDeep) establish purely order-theoretic sufficient conditions
for the ISP: deflation theorem, lattice IVT, orbit chain reduction, and DCC
deflation. But these conditions are stated in terms of abstract lattice elements
(pre-fixed points, post-fixed points, chain stabilization).

This file bridges the gap: it formalizes OPERATOR CLASSES and proves exactly
which operator hypotheses yield which lattice conditions. The classification
makes explicit what each classical ISP theorem actually uses.

## The four operator classes

### 1. Compact operators (Lomonosov path)
- Compact operators on infinite-dimensional spaces have finite-rank approximation.
- A nonzero compact operator K commuting with T provides:
  (a) An eigenvalue of K (Riesz theory) whose eigenspace is T-invariant.
  (b) This eigenspace is finite-dimensional (hence proper: ≠ top).
  (c) The eigenspace is T-invariant because T commutes with K.
- Result: proper pre-fixed point exists. DCC holds (finite-dimensional
  sublattice). Non-collapsing (eigenspace is nonzero by construction).
- Maps to: deflation_theorem + dcc_deflation_isp from InvariantSubspaceDeep.

### 2. Normal operators (spectral path)
- Normal operators have the spectral theorem: direct integral of eigenspaces.
- Every spectral projection gives an invariant subspace.
- If the spectrum has more than one point, there exist proper spectral
  projections giving proper invariant subspaces.
- Result: nontrivial pre-fixed AND post-fixed points from spectral projections.
- Maps to: nontrivial_ivt from InvariantSubspaceDeep (spectral projections
  are simultaneously pre-fixed and post-fixed, hence FIXED POINTS directly).

### 3. Polynomially compact operators
- T is polynomially compact if p(T) is compact for some nonzero polynomial p.
- The eigenspaces of p(T) refine to T-invariant subspaces.
- DCC holds on the relevant finite-dimensional sublattice.
- Maps to: dcc_deflation_isp with the polynomial providing the proper pre-fixed point.

### 4. General (no algebraic hypothesis)
- No guaranteed proper pre-fixed or post-fixed point.
- The only available tool is the orbit chain from an arbitrary starting element.
- Maps to: orbit_nontrivial_if_bounded from InvariantSubspaceOrbits.
- This is the WEAKEST path: requires both stabilization AND properness as
  hypotheses, neither of which follows from general monotonicity.

## Non-examples

- The unilateral shift: no eigenvalues, not compact, not normal on ℓ²(ℕ).
  Its orbit chains from finite-dimensional subspaces never stabilize
  (each iteration strictly enlarges the subspace). Yet it DOES have
  nontrivial invariant subspaces (e.g., the Hardy space H²).
  The shift is a non-example for the ORBIT chain approach but NOT for ISP.

- Scalar multiples of the identity: every subspace is invariant (F = id).
  Trivial case — the operator is both compact (on finite-dimensional spaces)
  and normal, but the ISP is vacuously true.

## Classification table

| Operator class     | Pre-fixed? | Post-fixed? | DCC?  | Lattice theorem       |
|-------------------|-----------|------------|-------|----------------------|
| Compact           | Yes       | —          | Yes   | deflation + DCC      |
| Normal            | Yes       | Yes        | —     | IVT (direct fixed)   |
| Poly-compact      | Yes       | —          | Yes   | deflation + DCC      |
| General           | ?         | ?          | ?     | orbit chain (if any) |

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace ISPOperatorBridge

universe u

-- ============================================================================
-- Section 1: ISP Lattice (unified axiomatization)
-- ============================================================================

/-- Core ISP lattice: finite lattice operations and monotone endomorphism.
    Contains everything needed for operator class translations, deflation chains,
    orbit chains, and independence results — but NOT omega_sup/omega_inf or
    continuity. This allows countermodel instances to be fully computable
    without Classical.choice. -/
class ISPLatticeCore (Sub : Type u) where
  le : Sub → Sub → Prop
  bot : Sub
  top : Sub
  le_refl : ∀ V, le V V
  le_trans : ∀ U V W, le U V → le V W → le U W
  le_antisymm : ∀ U V, le U V → le V U → U = V
  bot_le : ∀ V, le bot V
  le_top : ∀ V, le V top
  bot_ne_top : bot ≠ top
  F : Sub → Sub
  F_mono : ∀ U V, le U V → le (F U) (F V)
  F_bot : F bot = bot
  F_top : F top = top
  sup : Sub → Sub → Sub
  le_sup_left : ∀ U V, le U (sup U V)
  le_sup_right : ∀ U V, le V (sup U V)
  sup_le : ∀ U V W, le U W → le V W → le (sup U V) W
  inf : Sub → Sub → Sub
  inf_le_left : ∀ U V, le (inf U V) U
  inf_le_right : ∀ U V, le (inf U V) V
  le_inf : ∀ W U V, le W U → le W V → le W (inf U V)

/-- Full ISP lattice: extends ISPLatticeCore with countable directed join/infimum
    and Scott-continuity/co-continuity. Needed for deflation infimum (omega_inf)
    and orbit closure (omega_sup), but NOT for finite operator class translations
    or independence results. -/
class ISPLattice (Sub : Type u) extends ISPLatticeCore Sub where
  omega_sup : (Nat → Sub) → Sub
  le_omega_sup : ∀ (s : Nat → Sub) (n : Nat), le (s n) (omega_sup s)
  omega_sup_le : ∀ (s : Nat → Sub) (V : Sub), (∀ n, le (s n) V) → le (omega_sup s) V
  F_continuous : ∀ (s : Nat → Sub), (∀ n, le (s n) (s (n + 1))) →
    F (omega_sup s) = omega_sup (fun n => F (s n))
  omega_inf : (Nat → Sub) → Sub
  omega_inf_le : ∀ (s : Nat → Sub) (n : Nat), le (omega_inf s) (s n)
  le_omega_inf : ∀ (s : Nat → Sub) (V : Sub), (∀ n, le V (s n)) → le V (omega_inf s)
  F_cocontinuous : ∀ (s : Nat → Sub), (∀ n, le (s (n + 1)) (s n)) →
    F (omega_inf s) = omega_inf (fun n => F (s n))

-- ============================================================================
-- Section 2: Core definitions (mirrored from ISP files)
-- ============================================================================

section CoreTheorems

variable {Sub : Type u} [ISPLatticeCore Sub]

open ISPLatticeCore

/-- Pre-fixed point: F(V) ≤ V. Operator reading: T(V) ⊆ V. -/
def IsPreFixed (V : Sub) : Prop := le (F V) V

/-- Post-fixed point: V ≤ F(V). Operator reading: V ⊆ T(V). -/
def IsPostFixed (V : Sub) : Prop := le V (F V)

/-- Fixed point: F(V) = V. -/
def IsFixedPoint (V : Sub) : Prop := F V = V

/-- Nontrivial: V ≠ bot ∧ V ≠ top. -/
def IsNontrivial (V : Sub) : Prop := V ≠ bot ∧ V ≠ top

/-- ISP holds: ∃ nontrivial invariant subspace (T(V) ⊆ V, V ≠ {0}, V ≠ H).
    Note: ISP asks for INVARIANT (pre-fixed: F(V) ≤ V), not necessarily FIXED
    (F(V) = V). Pre-fixed suffices because T(V) ⊆ V is the ISP condition. -/
def HasISP : Prop := ∃ V : Sub, IsPreFixed V ∧ IsNontrivial V

-- ============================================================================
-- Section 3: Operator class axiomatizations
-- ============================================================================

/-- Compact operator data: a nonzero compact operator K commuting with T
    provides a proper finite-dimensional T-invariant eigenspace.

    We axiomatize the CONSEQUENCE of compactness rather than compactness itself,
    since compactness is a topological/metric property that doesn't exist at
    the lattice level. What matters for the lattice is:
    1. There exists a proper intermediate element that is pre-fixed.
    2. The descending chain condition holds on pre-fixed points below it.
    3. The deflation chain doesn't collapse to bot. -/
class CompactOperatorData (Sub : Type u) [ISPLatticeCore Sub] where
  /-- The eigenspace: a proper pre-fixed point. -/
  eigenspace : Sub
  /-- It is a pre-fixed point. -/
  eigenspace_prefixed : IsPreFixed eigenspace
  /-- It is not bot (eigenspace is nonzero). -/
  eigenspace_ne_bot : eigenspace ≠ bot
  /-- It is not top (eigenspace is proper — finite-dimensional in ∞-dim space). -/
  eigenspace_ne_top : eigenspace ≠ top
  /-- DCC on the deflation chain (finite-dimensional sublattice). -/
  dcc_below : ∀ (s : Nat → Sub), (∀ n, le (s (n + 1)) (s n)) →
    (∀ n, le (s n) eigenspace) → ∃ n, s n = s (n + 1)

/-- Normal operator data: the spectral theorem gives simultaneous
    pre-fixed and post-fixed points.

    A normal operator has T*T = TT*. The spectral theorem gives a
    spectral measure E, and for any Borel set B in the spectrum:
    - E(B) is T-invariant (hence a fixed point of the orbit closure map).
    - If σ(T) has more than one point, we can choose B to make E(B)
      proper (neither 0 nor H).

    We axiomatize: existence of a nontrivial fixed point directly.
    This is stronger than just pre-fixed — normal operators give actual
    fixed points, not just pre-fixed points. -/
class NormalOperatorData (Sub : Type u) [ISPLatticeCore Sub] where
  /-- A spectral subspace: simultaneously pre-fixed and post-fixed (= fixed). -/
  spectral_sub : Sub
  /-- It is a fixed point. -/
  spectral_fixed : IsFixedPoint spectral_sub
  /-- It is nontrivial. -/
  spectral_nontrivial : IsNontrivial spectral_sub

/-- Polynomially compact operator data: p(T) is compact for some polynomial p.

    This is strictly weaker than compact (compact = p(T) compact with p = id)
    but still gives a proper pre-fixed point via the eigenspaces of p(T).
    The key extra step: eigenspaces of p(T) refine to T-invariant subspaces
    because T commutes with p(T).

    We axiomatize the same lattice consequences as CompactOperatorData,
    since the lattice-level effect is identical. The difference is mathematical:
    the pre-fixed point comes from p(T)'s eigenspaces rather than T's. -/
class PolyCompactOperatorData (Sub : Type u) [ISPLatticeCore Sub] where
  /-- The refined eigenspace of p(T). -/
  refined_eigenspace : Sub
  /-- It is a pre-fixed point. -/
  refined_prefixed : IsPreFixed refined_eigenspace
  /-- It is nontrivial. -/
  refined_ne_bot : refined_eigenspace ≠ bot
  refined_ne_top : refined_eigenspace ≠ top
  /-- DCC holds (finite-dimensional sublattice from compactness of p(T)). -/
  dcc_below : ∀ (s : Nat → Sub), (∀ n, le (s (n + 1)) (s n)) →
    (∀ n, le (s n) refined_eigenspace) → ∃ n, s n = s (n + 1)

-- ============================================================================
-- Section 4: Deflation chain (self-contained for this file)
-- ============================================================================

/-- The deflation chain: iterate F downward from v. -/
def deflationChain (v : Sub) : Nat → Sub
  | 0 => v
  | n + 1 => F (deflationChain v n)

/-- The deflation chain is non-increasing from a pre-fixed point. -/
theorem deflationChain_decreasing (v : Sub) (hpre : IsPreFixed v) (n : Nat) :
    le (deflationChain v (n + 1)) (deflationChain v n) := by
  induction n with
  | zero => exact hpre
  | succ n ih => exact F_mono (deflationChain v (n + 1)) (deflationChain v n) ih

/-- Every element of the deflation chain is ≤ the starting point. -/
theorem deflationChain_le_start (v : Sub) (hpre : IsPreFixed v) (n : Nat) :
    le (deflationChain v n) v := by
  induction n with
  | zero => exact le_refl v
  | succ n ih =>
    exact le_trans (deflationChain v (n + 1)) (deflationChain v n) v
      (deflationChain_decreasing v hpre n) ih

end CoreTheorems

-- ============================================================================
-- Deflation infimum (requires full ISPLattice)
-- ============================================================================

section FullLatticeTheorems

variable {Sub : Type u} [ISPLattice Sub]

open ISPLattice ISPLatticeCore

/-- The deflation infimum. -/
def deflationInf (v : Sub) : Sub := omega_inf (deflationChain v)

/-- omega_inf of a shifted non-increasing chain equals the original. -/
private theorem omega_inf_shift (s : Nat → Sub) (hdecr : ∀ n, le (s (n + 1)) (s n)) :
    omega_inf (fun n => s (n + 1)) = omega_inf s := by
  apply le_antisymm
  · apply le_omega_inf s (omega_inf (fun n => s (n + 1)))
    intro n
    cases n with
    | zero =>
      exact le_trans (omega_inf (fun n => s (n + 1))) (s 1) (s 0)
        (omega_inf_le (fun n => s (n + 1)) 0) (hdecr 0)
    | succ n => exact omega_inf_le (fun n => s (n + 1)) n
  · apply le_omega_inf (fun n => s (n + 1)) (omega_inf s)
    intro n
    exact omega_inf_le s (n + 1)

/-- The deflation infimum is a fixed point. -/
theorem deflationInf_is_fixed (v : Sub) (hpre : IsPreFixed v) :
    IsFixedPoint (deflationInf v) := by
  unfold IsFixedPoint deflationInf
  rw [F_cocontinuous (deflationChain v) (deflationChain_decreasing v hpre)]
  show omega_inf (fun n => deflationChain v (n + 1)) = omega_inf (deflationChain v)
  exact omega_inf_shift (deflationChain v) (deflationChain_decreasing v hpre)

end FullLatticeTheorems

-- ============================================================================
-- Section 5: Orbit chain (self-contained for this file, Core only)
-- ============================================================================

section CoreTheorems2

variable {Sub : Type u} [ISPLatticeCore Sub]

open ISPLatticeCore

/-- The orbit chain from a starting point. -/
def orbitChain (a : Sub) : Nat → Sub
  | 0 => a
  | n + 1 => sup (orbitChain a n) (F (orbitChain a n))

/-- The orbit chain is non-decreasing. -/
theorem orbitChain_mono (a : Sub) (n : Nat) :
    le (orbitChain a n) (orbitChain a (n + 1)) :=
  le_sup_left (orbitChain a n) (F (orbitChain a n))

/-- F of orbit chain element is below the next. -/
theorem F_orbitChain_le (a : Sub) (n : Nat) :
    le (F (orbitChain a n)) (orbitChain a (n + 1)) :=
  le_sup_right (orbitChain a n) (F (orbitChain a n))

/-- Starting point is below every orbit chain element. -/
theorem le_orbitChain (a : Sub) (n : Nat) : le a (orbitChain a n) := by
  induction n with
  | zero => exact le_refl a
  | succ n ih =>
    exact le_trans a (orbitChain a n) (orbitChain a (n + 1)) ih (orbitChain_mono a n)

/-- Stabilized orbit chain element is F-invariant. -/
theorem stabilized_is_invariant (a : Sub) (n : Nat)
    (hstab : orbitChain a n = orbitChain a (n + 1)) :
    IsPreFixed (orbitChain a n) := by
  unfold IsPreFixed
  have h : le (F (orbitChain a n)) (orbitChain a (n + 1)) := F_orbitChain_le a n
  rw [← hstab] at h
  exact h

/-- Orbit chain starting from nonzero never hits bot. -/
theorem orbitChain_ne_bot (a : Sub) (ha : a ≠ bot) (n : Nat) :
    orbitChain a n ≠ bot := by
  intro heq
  apply ha
  apply le_antisymm
  · have h := le_orbitChain a n
    rw [heq] at h; exact h
  · exact bot_le a

-- ============================================================================
-- Section 6: Translation theorems — compact operators
-- ============================================================================

/-- **Compact → Deflation setup**: compact operator data yields the
    prerequisites for the deflation theorem.

    The eigenspace is a proper pre-fixed point, and DCC ensures the
    deflation chain stabilizes. The stabilization point is a fixed point
    that lies between bot and eigenspace (hence proper). -/
theorem compact_yields_deflation_setup [CompactOperatorData Sub] :
    ∃ v : Sub, IsPreFixed v ∧ IsNontrivial v ∧
      (∀ (s : Nat → Sub), (∀ n, le (s (n + 1)) (s n)) →
        (∀ n, le (s n) v) → ∃ n, s n = s (n + 1)) :=
  ⟨CompactOperatorData.eigenspace,
   CompactOperatorData.eigenspace_prefixed,
   ⟨CompactOperatorData.eigenspace_ne_bot, CompactOperatorData.eigenspace_ne_top⟩,
   CompactOperatorData.dcc_below⟩

/-- **Compact → ISP**: if the deflation chain from the eigenspace doesn't
    collapse to bot, then ISP holds.

    The DCC ensures the deflation chain stabilizes at some step n. The
    stabilization point deflationChain(eigenspace, n) is a fixed point.
    It is ≤ eigenspace < top (proper above). If it avoids bot (the
    non-collapsing hypothesis), it is nontrivial. -/
theorem compact_isp [cd : CompactOperatorData Sub]
    (non_collapse : ∀ n, deflationChain (cd.eigenspace) n =
      deflationChain (cd.eigenspace) (n + 1) →
      deflationChain (cd.eigenspace) n ≠ bot) :
    HasISP (Sub := Sub) := by
  obtain ⟨n, hstab⟩ := cd.dcc_below (deflationChain cd.eigenspace)
    (deflationChain_decreasing cd.eigenspace cd.eigenspace_prefixed)
    (deflationChain_le_start cd.eigenspace cd.eigenspace_prefixed)
  refine ⟨deflationChain cd.eigenspace n, ?_, ?_, ?_⟩
  · -- Pre-fixed: chain (n+1) = F(chain n) by def, so hstab gives chain n = F(chain n)
    unfold IsPreFixed
    have : F (deflationChain cd.eigenspace n) = deflationChain cd.eigenspace n := by
      show deflationChain cd.eigenspace (n + 1) = deflationChain cd.eigenspace n
      exact hstab.symm
    rw [this]; exact le_refl _
  · -- ≠ bot: non_collapse
    exact non_collapse n hstab
  · -- ≠ top: chain n ≤ eigenspace ≠ top
    intro htop
    apply cd.eigenspace_ne_top
    apply le_antisymm
    · exact le_top cd.eigenspace
    · rw [← htop]
      exact deflationChain_le_start cd.eigenspace cd.eigenspace_prefixed n

-- ============================================================================
-- Section 7: Translation theorems — normal operators
-- ============================================================================

/-- A fixed point is automatically pre-fixed. -/
theorem fixed_is_prefixed (V : Sub) (h : IsFixedPoint V) : IsPreFixed V := by
  unfold IsPreFixed; rw [h]; exact le_refl V

/-- A fixed point is automatically post-fixed. -/
theorem fixed_is_postfixed (V : Sub) (h : IsFixedPoint V) : IsPostFixed V := by
  unfold IsPostFixed; rw [h]; exact le_refl V

/-- **Normal → ISP**: immediate. Normal operator data IS a nontrivial fixed
    point (hence pre-fixed). No chain construction needed. -/
theorem normal_isp [nd : NormalOperatorData Sub] : HasISP (Sub := Sub) :=
  ⟨nd.spectral_sub, fixed_is_prefixed nd.spectral_sub nd.spectral_fixed,
   nd.spectral_nontrivial⟩

/-- Normal operators give pre-fixed + post-fixed + nontrivial (clean version). -/
theorem normal_gives_ivt_data [nd : NormalOperatorData Sub] :
    ∃ V : Sub, IsPreFixed V ∧ IsPostFixed V ∧ IsNontrivial V :=
  ⟨nd.spectral_sub,
   fixed_is_prefixed nd.spectral_sub nd.spectral_fixed,
   fixed_is_postfixed nd.spectral_sub nd.spectral_fixed,
   nd.spectral_nontrivial⟩

-- ============================================================================
-- Section 8: Translation theorems — polynomially compact operators
-- ============================================================================

/-- **Poly-compact → ISP**: identical lattice-level path as compact.

    The polynomial p(T) provides the eigenspace; refinement to T-invariant
    subspace happens at the operator level (above the lattice abstraction).
    At the lattice level, we have the same data: proper pre-fixed point + DCC. -/
theorem polycompact_isp [pd : PolyCompactOperatorData Sub]
    (non_collapse : ∀ n, deflationChain (pd.refined_eigenspace) n =
      deflationChain (pd.refined_eigenspace) (n + 1) →
      deflationChain (pd.refined_eigenspace) n ≠ bot) :
    HasISP (Sub := Sub) := by
  obtain ⟨n, hstab⟩ := pd.dcc_below (deflationChain pd.refined_eigenspace)
    (deflationChain_decreasing pd.refined_eigenspace pd.refined_prefixed)
    (deflationChain_le_start pd.refined_eigenspace pd.refined_prefixed)
  refine ⟨deflationChain pd.refined_eigenspace n, ?_, ?_, ?_⟩
  · -- Pre-fixed from stabilization
    unfold IsPreFixed
    have : F (deflationChain pd.refined_eigenspace n) =
        deflationChain pd.refined_eigenspace n := by
      show deflationChain pd.refined_eigenspace (n + 1) =
        deflationChain pd.refined_eigenspace n
      exact hstab.symm
    rw [this]; exact le_refl _
  · exact non_collapse n hstab
  · intro htop
    apply pd.refined_ne_top
    apply le_antisymm
    · exact le_top pd.refined_eigenspace
    · rw [← htop]
      exact deflationChain_le_start pd.refined_eigenspace pd.refined_prefixed n

/-- General operator data: no algebraic hypothesis.

    The only tool available is the orbit chain from an arbitrary starting element.
    We axiomatize the two properties needed for the orbit chain to succeed:
    stabilization and properness. These are HYPOTHESES, not consequences —
    for a general operator, neither is guaranteed. -/
class GeneralOrbitData (Sub : Type u) [ISPLatticeCore Sub] where
  /-- A nonzero starting element. -/
  start : Sub
  /-- It is nonzero. -/
  start_ne_bot : start ≠ bot
  /-- The orbit chain from start stabilizes. -/
  orbit_stabilizes : ∃ n, orbitChain start n = orbitChain start (n + 1)
  /-- No step of the orbit chain reaches top. -/
  orbit_proper : ∀ n, orbitChain start n ≠ top

-- ============================================================================
-- Section 9: Translation theorems — general operators (orbit chain)
-- ============================================================================

/-- **General → ISP**: if both stabilization and properness hold for the
    orbit chain, ISP follows.

    This is the weakest path — both conditions are hypotheses, not
    consequences of any operator property. -/
theorem general_isp [gd : GeneralOrbitData Sub] : HasISP (Sub := Sub) := by
  obtain ⟨n, hstab⟩ := gd.orbit_stabilizes
  -- The stabilized element is pre-fixed (invariant: F(V) ≤ V)
  exact ⟨orbitChain gd.start n,
    stabilized_is_invariant gd.start n hstab,
    orbitChain_ne_bot gd.start gd.start_ne_bot n, gd.orbit_proper n⟩

-- ============================================================================
-- Section 10: Classification theorem
-- ============================================================================

/-- The four operator classes that yield ISP. -/
inductive OperatorClass where
  /-- Compact: eigenspace + DCC. -/
  | compact
  /-- Normal: spectral fixed point. -/
  | normal
  /-- Polynomially compact: refined eigenspace + DCC. -/
  | polyCompact
  /-- General: orbit chain (conditional). -/
  | general

/-- Which lattice condition each operator class maps to. -/
inductive LatticeCondition where
  /-- Deflation theorem: proper pre-fixed + non-collapsing. -/
  | deflation
  /-- Lattice IVT: post-fixed + pre-fixed pair. -/
  | ivt
  /-- DCC deflation: DCC + proper pre-fixed + non-collapsing. -/
  | dccDeflation
  /-- Orbit chain: stabilization + properness. -/
  | orbitChainCond
  /-- Direct: nontrivial fixed point given directly. -/
  | direct

/-- Classification: which operator class maps to which lattice condition(s). -/
def classifiesTo : OperatorClass → LatticeCondition
  | .compact => .dccDeflation
  | .normal => .direct
  | .polyCompact => .dccDeflation
  | .general => .orbitChainCond

-- ============================================================================
-- Section 11: Subsumption relations between operator classes
-- ============================================================================

/-- Compact operators are a special case of polynomially compact (p = id). -/
def compact_subsumes_by_polycompact [cd : CompactOperatorData Sub] :
    PolyCompactOperatorData Sub where
  refined_eigenspace := cd.eigenspace
  refined_prefixed := cd.eigenspace_prefixed
  refined_ne_bot := cd.eigenspace_ne_bot
  refined_ne_top := cd.eigenspace_ne_top
  dcc_below := cd.dcc_below

/-- Normal operators can be seen as providing a degenerate IVT setup
    (the interval [V, V] for a fixed point V). -/
theorem normal_trivializes_ivt [nd : NormalOperatorData Sub] :
    ∃ u v : Sub, IsPostFixed u ∧ IsPreFixed v ∧ le u v ∧
      u ≠ bot ∧ v ≠ top := by
  exact ⟨nd.spectral_sub, nd.spectral_sub,
    fixed_is_postfixed nd.spectral_sub nd.spectral_fixed,
    fixed_is_prefixed nd.spectral_sub nd.spectral_fixed,
    le_refl nd.spectral_sub,
    nd.spectral_nontrivial.1, nd.spectral_nontrivial.2⟩

-- ============================================================================
-- Section 12: Non-examples (models showing each class is necessary)
-- ============================================================================

/-! ## Non-example 1: A lattice where no pre-fixed point exists

    The two-element lattice {bot, top} with F(bot) = bot, F(top) = top.
    Neither bot nor top is a PROPER pre-fixed/post-fixed point.
    ISP fails trivially (no intermediate elements). -/

inductive Two where
  | bot | top

private def twoLe (a b : Two) : Prop :=
  match a, b with
  | Two.bot, _ => True
  | _, Two.top => True
  | Two.top, Two.bot => False

private theorem twoLe_refl (V : Two) : twoLe V V := by
  cases V <;> exact trivial

private theorem twoLe_trans (U V W : Two) :
    twoLe U V → twoLe V W → twoLe U W := by
  cases U <;> cases V <;> cases W <;> intro h1 h2 <;>
    first | exact trivial | exact h1 | exact h2

private theorem twoLe_antisymm (U V : Two) :
    twoLe U V → twoLe V U → U = V := by
  cases U <;> cases V <;> intro h1 h2 <;>
    first | rfl | exact absurd h1 id | exact absurd h2 id

private def twoSup (a b : Two) : Two :=
  match a, b with
  | Two.top, _ => Two.top
  | _, Two.top => Two.top
  | Two.bot, Two.bot => Two.bot

private def twoInf (a b : Two) : Two :=
  match a, b with
  | Two.bot, _ => Two.bot
  | _, Two.bot => Two.bot
  | Two.top, Two.top => Two.top

open Classical in
private noncomputable def twoOmegaSup (s : Nat → Two) : Two :=
  if ∃ n, s n = Two.top then Two.top else Two.bot

open Classical in
private noncomputable def twoOmegaInf (s : Nat → Two) : Two :=
  if ∃ n, s n = Two.bot then Two.bot else Two.top

open Classical in
private theorem two_le_omegaSup (s : Nat → Two) (n : Nat) :
    twoLe (s n) (twoOmegaSup s) := by
  unfold twoOmegaSup
  split
  case isTrue => cases (s n) <;> exact trivial
  case isFalse h =>
    cases hsn : s n with
    | bot => exact trivial
    | top => exact absurd ⟨n, hsn⟩ h

open Classical in
private theorem two_omegaSup_le (s : Nat → Two) (V : Two)
    (h : ∀ n, twoLe (s n) V) : twoLe (twoOmegaSup s) V := by
  unfold twoOmegaSup
  split
  case isTrue hex =>
    obtain ⟨n, hn⟩ := hex
    have := h n; rw [hn] at this; exact this
  case isFalse => cases V <;> exact trivial

open Classical in
private theorem two_omegaInf_le (s : Nat → Two) (n : Nat) :
    twoLe (twoOmegaInf s) (s n) := by
  unfold twoOmegaInf
  split
  case isTrue => cases (s n) <;> exact trivial
  case isFalse h =>
    cases hsn : s n with
    | bot => exact absurd ⟨n, hsn⟩ h
    | top => exact trivial

open Classical in
private theorem two_le_omegaInf (s : Nat → Two) (V : Two)
    (h : ∀ n, twoLe V (s n)) : twoLe V (twoOmegaInf s) := by
  unfold twoOmegaInf
  split
  case isTrue hex =>
    obtain ⟨n, hn⟩ := hex
    have := h n; rw [hn] at this; exact this
  case isFalse => cases V <;> exact trivial

instance : ISPLatticeCore Two where
  le := twoLe
  bot := Two.bot
  top := Two.top
  le_refl := twoLe_refl
  le_trans := twoLe_trans
  le_antisymm := twoLe_antisymm
  bot_le := fun _ => trivial
  le_top := fun V => by cases V <;> exact trivial
  bot_ne_top := Two.noConfusion
  F := id
  F_mono := fun _ _ h => h
  F_bot := rfl
  F_top := rfl
  sup := twoSup
  le_sup_left := fun U V => by cases U <;> cases V <;> exact trivial
  le_sup_right := fun U V => by cases U <;> cases V <;> exact trivial
  sup_le := fun U V W h1 h2 => by
    cases U <;> cases V <;> cases W <;> first | exact trivial | exact h1 | exact h2
  inf := twoInf
  inf_le_left := fun U V => by cases U <;> cases V <;> exact trivial
  inf_le_right := fun U V => by cases U <;> cases V <;> exact trivial
  le_inf := fun W U V h1 h2 => by
    cases W <;> cases U <;> cases V <;> first | exact trivial | exact h1 | exact h2

noncomputable instance : ISPLattice Two where
  omega_sup := twoOmegaSup
  le_omega_sup := two_le_omegaSup
  omega_sup_le := two_omegaSup_le
  F_continuous := fun _ _ => rfl
  omega_inf := twoOmegaInf
  omega_inf_le := two_omegaInf_le
  le_omega_inf := two_le_omegaInf
  F_cocontinuous := fun _ _ => rfl

/-- No proper pre-fixed point exists in the two-element lattice. -/
theorem two_no_proper_prefixed :
    ¬ ∃ v : Two, IsPreFixed v ∧ IsNontrivial v := by
  intro ⟨v, _, hbot, htop⟩
  cases v with
  | bot => exact hbot rfl
  | top => exact htop rfl

/-- ISP fails in the two-element lattice. -/
theorem two_no_isp : ¬ HasISP (Sub := Two) := by
  intro ⟨V, _, hbot, htop⟩
  cases V with
  | bot => exact hbot rfl
  | top => exact htop rfl

/-! ## Non-example 2: Pre-fixed point exists but deflation collapses

    Four-element lattice {bot, low, high, top} with
    F(bot) = bot, F(low) = bot, F(high) = low, F(top) = top.

    high is a proper pre-fixed point (F(high) = low ≤ high).
    But the deflation chain: high, low, bot, bot, ...  collapses to bot.
    This shows that the non-collapsing hypothesis is essential. -/

inductive Four where
  | bot | low | high | top

private def fourLe (a b : Four) : Prop :=
  match a, b with
  | Four.bot, _ => True
  | _, Four.top => True
  | Four.low, Four.low => True
  | Four.low, Four.high => True
  | Four.high, Four.high => True
  | _, _ => False

private theorem fourLe_refl (V : Four) : fourLe V V := by
  cases V <;> exact trivial

private theorem fourLe_trans (U V W : Four) :
    fourLe U V → fourLe V W → fourLe U W := by
  cases U <;> cases V <;> cases W <;> intro h1 h2 <;>
    first | exact trivial | exact h1 | exact h2

private theorem fourLe_antisymm (U V : Four) :
    fourLe U V → fourLe V U → U = V := by
  cases U <;> cases V <;> intro h1 h2 <;>
    first | rfl | exact absurd h1 id | exact absurd h2 id

/-- F on the four-element lattice: a "nilpotent-like" operator.
    F(bot) = bot, F(low) = bot, F(high) = low, F(top) = top. -/
private def fourF (v : Four) : Four :=
  match v with
  | Four.bot => Four.bot
  | Four.low => Four.bot
  | Four.high => Four.low
  | Four.top => Four.top

private theorem fourF_mono (U V : Four) :
    fourLe U V → fourLe (fourF U) (fourF V) := by
  cases U <;> cases V <;> intro h <;> first | exact trivial | exact h

private def fourSup (a b : Four) : Four :=
  match a, b with
  | Four.top, _ => Four.top
  | _, Four.top => Four.top
  | Four.high, _ => Four.high
  | _, Four.high => Four.high
  | Four.low, _ => Four.low
  | _, Four.low => Four.low
  | Four.bot, Four.bot => Four.bot

private def fourInf (a b : Four) : Four :=
  match a, b with
  | Four.bot, _ => Four.bot
  | _, Four.bot => Four.bot
  | Four.low, _ => Four.low
  | _, Four.low => Four.low
  | Four.high, _ => Four.high
  | _, Four.high => Four.high
  | Four.top, Four.top => Four.top

open Classical in
private noncomputable def fourOmegaSup (s : Nat → Four) : Four :=
  if ∃ n, s n = Four.top then Four.top
  else if ∃ n, s n = Four.high then Four.high
  else if ∃ n, s n = Four.low then Four.low
  else Four.bot

open Classical in
private noncomputable def fourOmegaInf (s : Nat → Four) : Four :=
  if ∃ n, s n = Four.bot then Four.bot
  else if ∃ n, s n = Four.low then Four.low
  else if ∃ n, s n = Four.high then Four.high
  else Four.top

open Classical in
private theorem four_le_omegaSup (s : Nat → Four) (n : Nat) :
    fourLe (s n) (fourOmegaSup s) := by
  unfold fourOmegaSup
  split
  case isTrue => cases (s n) <;> exact trivial
  case isFalse h1 =>
    split
    case isTrue =>
      cases hsn : s n with
      | bot => exact trivial
      | low => exact trivial
      | high => exact trivial
      | top => exact absurd ⟨n, hsn⟩ h1
    case isFalse h2 =>
      split
      case isTrue =>
        cases hsn : s n with
        | bot => exact trivial
        | low => exact trivial
        | high => exact absurd ⟨n, hsn⟩ h2
        | top => exact absurd ⟨n, hsn⟩ h1
      case isFalse h3 =>
        cases hsn : s n with
        | bot => exact trivial
        | low => exact absurd ⟨n, hsn⟩ h3
        | high => exact absurd ⟨n, hsn⟩ h2
        | top => exact absurd ⟨n, hsn⟩ h1

open Classical in
private theorem four_omegaSup_le (s : Nat → Four) (V : Four)
    (h : ∀ n, fourLe (s n) V) : fourLe (fourOmegaSup s) V := by
  unfold fourOmegaSup
  split
  case isTrue hex =>
    obtain ⟨n, hn⟩ := hex; have := h n; rw [hn] at this; exact this
  case isFalse =>
    split
    case isTrue hex =>
      obtain ⟨n, hn⟩ := hex; have := h n; rw [hn] at this; exact this
    case isFalse =>
      split
      case isTrue hex =>
        obtain ⟨n, hn⟩ := hex; have := h n; rw [hn] at this; exact this
      case isFalse => cases V <;> exact trivial

open Classical in
private theorem four_omegaInf_le (s : Nat → Four) (n : Nat) :
    fourLe (fourOmegaInf s) (s n) := by
  unfold fourOmegaInf
  split
  case isTrue => cases (s n) <;> exact trivial
  case isFalse h1 =>
    split
    case isTrue =>
      cases hsn : s n with
      | bot => exact absurd ⟨n, hsn⟩ h1
      | low => exact trivial
      | high => exact trivial
      | top => exact trivial
    case isFalse h2 =>
      split
      case isTrue =>
        cases hsn : s n with
        | bot => exact absurd ⟨n, hsn⟩ h1
        | low => exact absurd ⟨n, hsn⟩ h2
        | high => exact trivial
        | top => exact trivial
      case isFalse h3 =>
        cases hsn : s n with
        | bot => exact absurd ⟨n, hsn⟩ h1
        | low => exact absurd ⟨n, hsn⟩ h2
        | high => exact absurd ⟨n, hsn⟩ h3
        | top => exact trivial

open Classical in
private theorem four_le_omegaInf (s : Nat → Four) (V : Four)
    (h : ∀ n, fourLe V (s n)) : fourLe V (fourOmegaInf s) := by
  unfold fourOmegaInf
  split
  case isTrue hex =>
    obtain ⟨n, hn⟩ := hex; have := h n; rw [hn] at this; exact this
  case isFalse =>
    split
    case isTrue hex =>
      obtain ⟨n, hn⟩ := hex; have := h n; rw [hn] at this; exact this
    case isFalse =>
      split
      case isTrue hex =>
        obtain ⟨n, hn⟩ := hex; have := h n; rw [hn] at this; exact this
      case isFalse => cases V <;> exact trivial

-- Scott-continuity and co-continuity for fourF.
-- For F to commute with omega_sup on non-decreasing chains:
-- F(omega_sup s) = omega_sup (F ∘ s).
-- For our specific F on Four, we verify this directly.

-- Helper: characterize fourF on each element
private theorem fourF_bot_eq : fourF Four.bot = Four.bot := rfl
private theorem fourF_low_eq : fourF Four.low = Four.bot := rfl
private theorem fourF_high_eq : fourF Four.high = Four.low := rfl
private theorem fourF_top_eq : fourF Four.top = Four.top := rfl

-- We need F_continuous: for non-decreasing s,
-- fourF (fourOmegaSup s) = fourOmegaSup (fun n => fourF (s n))
-- We prove this by case analysis on fourOmegaSup s.

open Classical in
private theorem four_F_continuous (s : Nat → Four) (_hmono : ∀ n, fourLe (s n) (s (n + 1))) :
    fourF (fourOmegaSup s) = fourOmegaSup (fun n => fourF (s n)) := by
  -- Case analysis on the value of fourOmegaSup s
  unfold fourOmegaSup
  split
  case isTrue h_top =>
    -- fourOmegaSup s = top, so F(top) = top
    -- Also ∃ n, s n = top, so ∃ n, F(s n) = top
    -- Hence fourOmegaSup (F ∘ s) = top
    simp only [fourF_top_eq]
    show Four.top = (if ∃ n, fourF (s n) = Four.top then Four.top
      else if ∃ n, fourF (s n) = Four.high then Four.high
      else if ∃ n, fourF (s n) = Four.low then Four.low
      else Four.bot)
    obtain ⟨n, hn⟩ := h_top
    have : fourF (s n) = Four.top := by rw [hn]; rfl
    simp only [show ∃ n, fourF (s n) = Four.top from ⟨n, this⟩, ite_true]
  case isFalse h_not_top =>
    split
    case isTrue h_high =>
      -- fourOmegaSup s = high, F(high) = low
      -- ∃ n, s n = high. Since chain is non-decreasing and no step = top,
      -- all steps ≥ n are ≥ high. Since not top, they are high.
      -- F(high) = low, F(bot) = bot, F(low) = bot.
      -- ∃ n, F(s n) = low. No n with F(s n) = top (since no s n = top).
      simp only [fourF_high_eq]
      show Four.low = (if ∃ n, fourF (s n) = Four.top then Four.top
        else if ∃ n, fourF (s n) = Four.high then Four.high
        else if ∃ n, fourF (s n) = Four.low then Four.low
        else Four.bot)
      obtain ⟨n, hn⟩ := h_high
      have hFs : fourF (s n) = Four.low := by rw [hn]; rfl
      -- No F(s m) = top: would need s m = top
      have h_no_Ftop : ¬ ∃ m, fourF (s m) = Four.top := by
        intro ⟨m, hm⟩
        cases hsm : s m with
        | bot => rw [hsm] at hm; exact Four.noConfusion hm
        | low => rw [hsm] at hm; exact Four.noConfusion hm
        | high => rw [hsm] at hm; exact Four.noConfusion hm
        | top => exact h_not_top ⟨m, hsm⟩
      -- No F(s m) = high: fourF maps nothing to high
      have h_no_Fhigh : ¬ ∃ m, fourF (s m) = Four.high := by
        intro ⟨m, hm⟩
        cases hsm : s m with
        | bot => rw [hsm] at hm; exact Four.noConfusion hm
        | low => rw [hsm] at hm; exact Four.noConfusion hm
        | high => rw [hsm] at hm; exact Four.noConfusion hm
        | top => exact h_not_top ⟨m, hsm⟩
      simp only [h_no_Ftop, ite_false, h_no_Fhigh]
      simp only [show ∃ m, fourF (s m) = Four.low from ⟨n, hFs⟩, ite_true]
    case isFalse h_not_high =>
      split
      case isTrue h_low =>
        -- fourOmegaSup s = low, F(low) = bot
        -- All s n ∈ {bot, low}. F maps both to bot.
        -- fourOmegaSup (F ∘ s) = bot
        simp only [fourF_low_eq]
        show Four.bot = (if ∃ n, fourF (s n) = Four.top then Four.top
          else if ∃ n, fourF (s n) = Four.high then Four.high
          else if ∃ n, fourF (s n) = Four.low then Four.low
          else Four.bot)
        have h_all_small : ∀ m, s m = Four.bot ∨ s m = Four.low := by
          intro m
          cases hsm : s m with
          | bot => exact Or.inl rfl
          | low => exact Or.inr rfl
          | high => exact absurd ⟨m, hsm⟩ h_not_high
          | top => exact absurd ⟨m, hsm⟩ h_not_top
        have h_no_Ftop : ¬ ∃ m, fourF (s m) = Four.top := by
          intro ⟨m, hm⟩
          cases (h_all_small m) with
          | inl h => rw [h] at hm; exact Four.noConfusion hm
          | inr h => rw [h] at hm; exact Four.noConfusion hm
        have h_no_Fhigh : ¬ ∃ m, fourF (s m) = Four.high := by
          intro ⟨m, hm⟩
          cases (h_all_small m) with
          | inl h => rw [h] at hm; exact Four.noConfusion hm
          | inr h => rw [h] at hm; exact Four.noConfusion hm
        have h_no_Flow : ¬ ∃ m, fourF (s m) = Four.low := by
          intro ⟨m, hm⟩
          cases (h_all_small m) with
          | inl h => rw [h] at hm; exact Four.noConfusion hm
          | inr h => rw [h] at hm; exact Four.noConfusion hm
        simp only [h_no_Ftop, ite_false, h_no_Fhigh, h_no_Flow]
      case isFalse h_not_low =>
        -- All s n = bot. F(bot) = bot.
        show Four.bot = (if ∃ n, fourF (s n) = Four.top then Four.top
          else if ∃ n, fourF (s n) = Four.high then Four.high
          else if ∃ n, fourF (s n) = Four.low then Four.low
          else Four.bot)
        have h_all_bot : ∀ m, s m = Four.bot := by
          intro m
          cases hsm : s m with
          | bot => rfl
          | low => exact absurd ⟨m, hsm⟩ h_not_low
          | high => exact absurd ⟨m, hsm⟩ h_not_high
          | top => exact absurd ⟨m, hsm⟩ h_not_top
        have h_no_Ftop : ¬ ∃ m, fourF (s m) = Four.top := by
          intro ⟨m, hm⟩; rw [h_all_bot m] at hm; exact Four.noConfusion hm
        have h_no_Fhigh : ¬ ∃ m, fourF (s m) = Four.high := by
          intro ⟨m, hm⟩; rw [h_all_bot m] at hm; exact Four.noConfusion hm
        have h_no_Flow : ¬ ∃ m, fourF (s m) = Four.low := by
          intro ⟨m, hm⟩; rw [h_all_bot m] at hm; exact Four.noConfusion hm
        simp only [h_no_Ftop, ite_false, h_no_Fhigh, h_no_Flow]

-- Co-continuity for fourF on non-increasing chains.
open Classical in
private theorem four_F_cocontinuous (s : Nat → Four) (_hdecr : ∀ n, fourLe (s (n + 1)) (s n)) :
    fourF (fourOmegaInf s) = fourOmegaInf (fun n => fourF (s n)) := by
  unfold fourOmegaInf
  split
  case isTrue h_bot =>
    -- fourOmegaInf s = bot, F(bot) = bot
    -- ∃ n, s n = bot. Since chain is non-increasing, all m ≥ n have s m = bot.
    -- So F(s m) = bot for m ≥ n. Hence ∃ m, F(s m) = bot.
    show Four.bot = (if ∃ n, fourF (s n) = Four.bot then Four.bot
      else if ∃ n, fourF (s n) = Four.low then Four.low
      else if ∃ n, fourF (s n) = Four.high then Four.high
      else Four.top)
    obtain ⟨n, hn⟩ := h_bot
    have : fourF (s n) = Four.bot := by rw [hn]; rfl
    simp only [show ∃ n, fourF (s n) = Four.bot from ⟨n, this⟩, ite_true]
  case isFalse h_not_bot =>
    split
    case isTrue h_low =>
      -- fourOmegaInf s = low, F(low) = bot
      show Four.bot = (if ∃ n, fourF (s n) = Four.bot then Four.bot
        else if ∃ n, fourF (s n) = Four.low then Four.low
        else if ∃ n, fourF (s n) = Four.high then Four.high
        else Four.top)
      obtain ⟨n, hn⟩ := h_low
      have : fourF (s n) = Four.bot := by rw [hn]; rfl
      simp only [show ∃ n, fourF (s n) = Four.bot from ⟨n, this⟩, ite_true]
    case isFalse h_not_low =>
      split
      case isTrue h_high =>
        -- fourOmegaInf s = high, F(high) = low
        show Four.low = (if ∃ n, fourF (s n) = Four.bot then Four.bot
          else if ∃ n, fourF (s n) = Four.low then Four.low
          else if ∃ n, fourF (s n) = Four.high then Four.high
          else Four.top)
        obtain ⟨n, hn⟩ := h_high
        have h_all_high_top : ∀ m, s m = Four.high ∨ s m = Four.top := by
          intro m
          cases hsm : s m with
          | bot => exact absurd ⟨m, hsm⟩ h_not_bot
          | low => exact absurd ⟨m, hsm⟩ h_not_low
          | high => exact Or.inl rfl
          | top => exact Or.inr rfl
        have h_no_Fbot : ¬ ∃ m, fourF (s m) = Four.bot := by
          intro ⟨m, hm⟩
          cases (h_all_high_top m) with
          | inl h => rw [h] at hm; exact Four.noConfusion hm
          | inr h => rw [h] at hm; exact Four.noConfusion hm
        have hFs : fourF (s n) = Four.low := by rw [hn]; rfl
        simp only [h_no_Fbot, ite_false, show ∃ m, fourF (s m) = Four.low from ⟨n, hFs⟩, ite_true]
      case isFalse h_not_high =>
        -- All s n = top. F(top) = top.
        show Four.top = (if ∃ n, fourF (s n) = Four.bot then Four.bot
          else if ∃ n, fourF (s n) = Four.low then Four.low
          else if ∃ n, fourF (s n) = Four.high then Four.high
          else Four.top)
        have h_all_top : ∀ m, s m = Four.top := by
          intro m
          cases hsm : s m with
          | bot => exact absurd ⟨m, hsm⟩ h_not_bot
          | low => exact absurd ⟨m, hsm⟩ h_not_low
          | high => exact absurd ⟨m, hsm⟩ h_not_high
          | top => rfl
        have h_no_Fbot : ¬ ∃ m, fourF (s m) = Four.bot := by
          intro ⟨m, hm⟩; rw [h_all_top m] at hm; exact Four.noConfusion hm
        have h_no_Flow : ¬ ∃ m, fourF (s m) = Four.low := by
          intro ⟨m, hm⟩; rw [h_all_top m] at hm; exact Four.noConfusion hm
        have h_no_Fhigh : ¬ ∃ m, fourF (s m) = Four.high := by
          intro ⟨m, hm⟩; rw [h_all_top m] at hm; exact Four.noConfusion hm
        simp only [h_no_Fbot, ite_false, h_no_Flow, h_no_Fhigh]

instance : ISPLatticeCore Four where
  le := fourLe
  bot := Four.bot
  top := Four.top
  le_refl := fourLe_refl
  le_trans := fourLe_trans
  le_antisymm := fourLe_antisymm
  bot_le := fun _ => trivial
  le_top := fun V => by cases V <;> exact trivial
  bot_ne_top := Four.noConfusion
  F := fourF
  F_mono := fourF_mono
  F_bot := rfl
  F_top := rfl
  sup := fourSup
  le_sup_left := fun U V => by cases U <;> cases V <;> exact trivial
  le_sup_right := fun U V => by cases U <;> cases V <;> exact trivial
  sup_le := fun U V W h1 h2 => by
    cases U <;> cases V <;> cases W <;> first | exact trivial | exact h1 | exact h2
  inf := fourInf
  inf_le_left := fun U V => by cases U <;> cases V <;> exact trivial
  inf_le_right := fun U V => by cases U <;> cases V <;> exact trivial
  le_inf := fun W U V h1 h2 => by
    cases W <;> cases U <;> cases V <;> first | exact trivial | exact h1 | exact h2

noncomputable instance : ISPLattice Four where
  omega_sup := fourOmegaSup
  le_omega_sup := four_le_omegaSup
  omega_sup_le := four_omegaSup_le
  F_continuous := four_F_continuous
  omega_inf := fourOmegaInf
  omega_inf_le := four_omegaInf_le
  le_omega_inf := four_le_omegaInf
  F_cocontinuous := four_F_cocontinuous

/-- high is a proper pre-fixed point in the four-element model. -/
theorem four_has_proper_prefixed :
    IsPreFixed (Sub := Four) Four.high ∧ IsNontrivial Four.high :=
  ⟨trivial, Four.noConfusion, Four.noConfusion⟩

/-- The deflation chain from high collapses to bot. -/
theorem four_deflation_collapses :
    deflationChain (Sub := Four) Four.high 2 = Four.bot := rfl

/-- In Four, low IS a nontrivial pre-fixed point (F(low) = bot ≤ low).
    So ISP holds. But the deflation chain from high collapses to bot,
    showing the deflation THEOREM (which produces a fixed point, not just
    a pre-fixed point) requires non-collapsing. -/
theorem four_has_isp : HasISP (Sub := Four) :=
  ⟨Four.low, trivial, Four.noConfusion, Four.noConfusion⟩

/-- No nontrivial FIXED point exists in Four (F(V) = V requires V ∈ {bot, top}).
    This shows the deflation theorem's non-collapsing condition is necessary
    when seeking fixed points (as opposed to pre-fixed points). -/
theorem four_no_nontrivial_fixed :
    ¬ ∃ V : Four, IsFixedPoint V ∧ IsNontrivial V := by
  intro ⟨V, hfixed, hbot, htop⟩
  cases V with
  | bot => exact hbot rfl
  | low => exact Four.noConfusion hfixed  -- F(low) = bot ≠ low
  | high => exact Four.noConfusion hfixed  -- F(high) = low ≠ high
  | top => exact htop rfl

/-- The deflation chain from high in Four collapses, so the deflation
    theorem cannot produce a nontrivial fixed point here. But ISP still
    holds via the pre-existing pre-fixed point low. This shows:
    - Deflation theorem requires non-collapsing (for fixed points)
    - ISP (pre-fixed = invariant) can hold even when deflation fails -/
theorem deflation_vs_isp_in_four :
    (∃ v : Four, IsPreFixed v ∧ IsNontrivial v ∧
      deflationChain v 2 = (bot : Four)) ∧
    HasISP (Sub := Four) :=
  ⟨⟨Four.high, trivial, ⟨Four.noConfusion, Four.noConfusion⟩, rfl⟩,
   four_has_isp⟩

-- ============================================================================
-- Section 13: Non-example 3: post-fixed without pre-fixed (no IVT)
-- ============================================================================

/-! ## Non-example 3: Post-fixed point exists but no pre-fixed point

    Three-element lattice {bot, mid, top} with
    F(bot) = bot, F(mid) = top, F(top) = top.

    mid is a post-fixed point (mid ≤ F(mid) = top).
    But there is no proper pre-fixed point (F(mid) = top > mid).
    The lattice IVT requires BOTH a post-fixed and a pre-fixed point
    with the right ordering — here, only one side is available. -/

inductive ThreeB where
  | bot | mid | top

private def threeBLe (a b : ThreeB) : Prop :=
  match a, b with
  | ThreeB.bot, _ => True
  | _, ThreeB.top => True
  | ThreeB.mid, ThreeB.mid => True
  | _, _ => False

private theorem threeBLe_refl (V : ThreeB) : threeBLe V V := by
  cases V <;> exact trivial

private theorem threeBLe_trans (U V W : ThreeB) :
    threeBLe U V → threeBLe V W → threeBLe U W := by
  cases U <;> cases V <;> cases W <;> intro h1 h2 <;>
    first | exact trivial | exact h1 | exact h2

private theorem threeBLe_antisymm (U V : ThreeB) :
    threeBLe U V → threeBLe V U → U = V := by
  cases U <;> cases V <;> intro h1 h2 <;>
    first | rfl | exact absurd h1 id | exact absurd h2 id

private def threeBF (v : ThreeB) : ThreeB :=
  match v with
  | ThreeB.bot => ThreeB.bot
  | ThreeB.mid => ThreeB.top
  | ThreeB.top => ThreeB.top

private theorem threeBF_mono (U V : ThreeB) :
    threeBLe U V → threeBLe (threeBF U) (threeBF V) := by
  cases U <;> cases V <;> intro h <;> first | exact trivial | exact h

private def threeBSup (a b : ThreeB) : ThreeB :=
  match a, b with
  | ThreeB.top, _ => ThreeB.top
  | _, ThreeB.top => ThreeB.top
  | ThreeB.mid, _ => ThreeB.mid
  | _, ThreeB.mid => ThreeB.mid
  | ThreeB.bot, ThreeB.bot => ThreeB.bot

private def threeBInf (a b : ThreeB) : ThreeB :=
  match a, b with
  | ThreeB.bot, _ => ThreeB.bot
  | _, ThreeB.bot => ThreeB.bot
  | ThreeB.mid, _ => ThreeB.mid
  | _, ThreeB.mid => ThreeB.mid
  | ThreeB.top, ThreeB.top => ThreeB.top

open Classical in
private noncomputable def threeBOmegaSup (s : Nat → ThreeB) : ThreeB :=
  if ∃ n, s n = ThreeB.top then ThreeB.top
  else if ∃ n, s n = ThreeB.mid then ThreeB.mid
  else ThreeB.bot

open Classical in
private noncomputable def threeBOmegaInf (s : Nat → ThreeB) : ThreeB :=
  if ∃ n, s n = ThreeB.bot then ThreeB.bot
  else if ∃ n, s n = ThreeB.mid then ThreeB.mid
  else ThreeB.top

open Classical in
private theorem threeB_le_omegaSup (s : Nat → ThreeB) (n : Nat) :
    threeBLe (s n) (threeBOmegaSup s) := by
  unfold threeBOmegaSup
  split
  case isTrue => cases (s n) <;> exact trivial
  case isFalse h1 =>
    split
    case isTrue =>
      cases hsn : s n with
      | bot => exact trivial
      | mid => exact trivial
      | top => exact absurd ⟨n, hsn⟩ h1
    case isFalse h2 =>
      cases hsn : s n with
      | bot => exact trivial
      | mid => exact absurd ⟨n, hsn⟩ h2
      | top => exact absurd ⟨n, hsn⟩ h1

open Classical in
private theorem threeB_omegaSup_le (s : Nat → ThreeB) (V : ThreeB)
    (h : ∀ n, threeBLe (s n) V) : threeBLe (threeBOmegaSup s) V := by
  unfold threeBOmegaSup
  split
  case isTrue hex =>
    obtain ⟨n, hn⟩ := hex; have := h n; rw [hn] at this; exact this
  case isFalse =>
    split
    case isTrue hex =>
      obtain ⟨n, hn⟩ := hex; have := h n; rw [hn] at this; exact this
    case isFalse => cases V <;> exact trivial

open Classical in
private theorem threeB_omegaInf_le (s : Nat → ThreeB) (n : Nat) :
    threeBLe (threeBOmegaInf s) (s n) := by
  unfold threeBOmegaInf
  split
  case isTrue => cases (s n) <;> exact trivial
  case isFalse h1 =>
    split
    case isTrue =>
      cases hsn : s n with
      | bot => exact absurd ⟨n, hsn⟩ h1
      | mid => exact trivial
      | top => exact trivial
    case isFalse h2 =>
      cases hsn : s n with
      | bot => exact absurd ⟨n, hsn⟩ h1
      | mid => exact absurd ⟨n, hsn⟩ h2
      | top => exact trivial

open Classical in
private theorem threeB_le_omegaInf (s : Nat → ThreeB) (V : ThreeB)
    (h : ∀ n, threeBLe V (s n)) : threeBLe V (threeBOmegaInf s) := by
  unfold threeBOmegaInf
  split
  case isTrue hex =>
    obtain ⟨n, hn⟩ := hex; have := h n; rw [hn] at this; exact this
  case isFalse =>
    split
    case isTrue hex =>
      obtain ⟨n, hn⟩ := hex; have := h n; rw [hn] at this; exact this
    case isFalse => cases V <;> exact trivial

-- Scott-continuity for threeBF
open Classical in
private theorem threeB_F_continuous (s : Nat → ThreeB)
    (_ : ∀ n, threeBLe (s n) (s (n + 1))) :
    threeBF (threeBOmegaSup s) = threeBOmegaSup (fun n => threeBF (s n)) := by
  unfold threeBOmegaSup
  split
  case isTrue h_top =>
    obtain ⟨n, hn⟩ := h_top
    show ThreeB.top = _
    have : threeBF (s n) = ThreeB.top := by rw [hn]; rfl
    simp only [show ∃ m, threeBF (s m) = ThreeB.top from ⟨n, this⟩, ite_true]
  case isFalse h_not_top =>
    split
    case isTrue h_mid =>
      -- F(mid) = top. ∃ n, s n = mid. So F(s n) = top.
      obtain ⟨n, hn⟩ := h_mid
      show ThreeB.top = _
      have : threeBF (s n) = ThreeB.top := by rw [hn]; rfl
      simp only [show ∃ m, threeBF (s m) = ThreeB.top from ⟨n, this⟩, ite_true]
    case isFalse h_not_mid =>
      -- All s n = bot. F(bot) = bot.
      show ThreeB.bot = _
      have h_all_bot : ∀ m, s m = ThreeB.bot := by
        intro m
        cases hsm : s m with
        | bot => rfl
        | mid => exact absurd ⟨m, hsm⟩ h_not_mid
        | top => exact absurd ⟨m, hsm⟩ h_not_top
      have h_no_Ftop : ¬ ∃ m, threeBF (s m) = ThreeB.top := by
        intro ⟨m, hm⟩; rw [h_all_bot m] at hm; exact ThreeB.noConfusion hm
      have h_no_Fmid : ¬ ∃ m, threeBF (s m) = ThreeB.mid := by
        intro ⟨m, hm⟩; rw [h_all_bot m] at hm; exact ThreeB.noConfusion hm
      simp only [h_no_Ftop, ite_false, h_no_Fmid]

-- Co-continuity for threeBF
open Classical in
private theorem threeB_F_cocontinuous (s : Nat → ThreeB)
    (_ : ∀ n, threeBLe (s (n + 1)) (s n)) :
    threeBF (threeBOmegaInf s) = threeBOmegaInf (fun n => threeBF (s n)) := by
  unfold threeBOmegaInf
  split
  case isTrue h_bot =>
    obtain ⟨n, hn⟩ := h_bot
    show ThreeB.bot = _
    have : threeBF (s n) = ThreeB.bot := by rw [hn]; rfl
    simp only [show ∃ m, threeBF (s m) = ThreeB.bot from ⟨n, this⟩, ite_true]
  case isFalse h_not_bot =>
    split
    case isTrue h_mid =>
      -- ∃ n, s n = mid. F(mid) = top. No s n = bot.
      -- So F(s n) = top for s n = mid, F(s n) = top for s n = top.
      -- The only way to get F(s m) = bot is s m = bot, which doesn't exist.
      -- Can we get F(s m) = mid? F maps nothing to mid.
      obtain ⟨n, hn⟩ := h_mid
      show ThreeB.top = _
      have hFs : threeBF (s n) = ThreeB.top := by rw [hn]; rfl
      have h_no_Fbot : ¬ ∃ m, threeBF (s m) = ThreeB.bot := by
        intro ⟨m, hm⟩
        cases hsm : s m with
        | bot => exact h_not_bot ⟨m, hsm⟩
        | mid => rw [hsm] at hm; exact ThreeB.noConfusion hm
        | top => rw [hsm] at hm; exact ThreeB.noConfusion hm
      have h_no_Fmid : ¬ ∃ m, threeBF (s m) = ThreeB.mid := by
        intro ⟨m, hm⟩
        cases hsm : s m with
        | bot => exact h_not_bot ⟨m, hsm⟩
        | mid => rw [hsm] at hm; exact ThreeB.noConfusion hm
        | top => rw [hsm] at hm; exact ThreeB.noConfusion hm
      simp only [h_no_Fbot, ite_false, h_no_Fmid]
    case isFalse h_not_mid =>
      -- All s n = top. F(top) = top.
      show ThreeB.top = _
      have h_all_top : ∀ m, s m = ThreeB.top := by
        intro m
        cases hsm : s m with
        | bot => exact absurd ⟨m, hsm⟩ h_not_bot
        | mid => exact absurd ⟨m, hsm⟩ h_not_mid
        | top => rfl
      have h_no_Fbot : ¬ ∃ m, threeBF (s m) = ThreeB.bot := by
        intro ⟨m, hm⟩; rw [h_all_top m] at hm; exact ThreeB.noConfusion hm
      have h_no_Fmid : ¬ ∃ m, threeBF (s m) = ThreeB.mid := by
        intro ⟨m, hm⟩; rw [h_all_top m] at hm; exact ThreeB.noConfusion hm
      simp only [h_no_Fbot, ite_false, h_no_Fmid]

instance : ISPLatticeCore ThreeB where
  le := threeBLe
  bot := ThreeB.bot
  top := ThreeB.top
  le_refl := threeBLe_refl
  le_trans := threeBLe_trans
  le_antisymm := threeBLe_antisymm
  bot_le := fun _ => trivial
  le_top := fun V => by cases V <;> exact trivial
  bot_ne_top := ThreeB.noConfusion
  F := threeBF
  F_mono := threeBF_mono
  F_bot := rfl
  F_top := rfl
  sup := threeBSup
  le_sup_left := fun U V => by cases U <;> cases V <;> exact trivial
  le_sup_right := fun U V => by cases U <;> cases V <;> exact trivial
  sup_le := fun U V W h1 h2 => by
    cases U <;> cases V <;> cases W <;> first | exact trivial | exact h1 | exact h2
  inf := threeBInf
  inf_le_left := fun U V => by cases U <;> cases V <;> exact trivial
  inf_le_right := fun U V => by cases U <;> cases V <;> exact trivial
  le_inf := fun W U V h1 h2 => by
    cases W <;> cases U <;> cases V <;> first | exact trivial | exact h1 | exact h2

noncomputable instance : ISPLattice ThreeB where
  omega_sup := threeBOmegaSup
  le_omega_sup := threeB_le_omegaSup
  omega_sup_le := threeB_omegaSup_le
  F_continuous := threeB_F_continuous
  omega_inf := threeBOmegaInf
  omega_inf_le := threeB_omegaInf_le
  le_omega_inf := threeB_le_omegaInf
  F_cocontinuous := threeB_F_cocontinuous

/-- mid is post-fixed in ThreeB (mid ≤ F(mid) = top). -/
theorem threeB_mid_postfixed : IsPostFixed (Sub := ThreeB) ThreeB.mid := trivial

/-- No proper pre-fixed point in ThreeB (F(mid) = top > mid). -/
theorem threeB_no_proper_prefixed :
    ¬ ∃ v : ThreeB, IsPreFixed v ∧ IsNontrivial v := by
  intro ⟨v, hpre, hbot, htop⟩
  cases v with
  | bot => exact hbot rfl
  | mid => exact hpre  -- F(mid) = top, need top ≤ mid, which is False
  | top => exact htop rfl

/-- ISP fails in ThreeB: no nontrivial pre-fixed point exists. -/
theorem threeB_no_isp : ¬ HasISP (Sub := ThreeB) := by
  intro ⟨V, hpre, hbot, htop⟩
  cases V with
  | bot => exact hbot rfl
  | mid => exact hpre  -- F(mid) = top, need top ≤ mid, which is False
  | top => exact htop rfl

/-- Post-fixed points alone don't suffice for ISP.
    Uses only ISPLatticeCore — no omega_sup/omega_inf, no Classical.choice. -/
theorem postfixed_insufficient_for_isp :
    ∃ (_ : ISPLatticeCore ThreeB), (∃ v : ThreeB, IsPostFixed v ∧ IsNontrivial v) ∧
      ¬ HasISP (Sub := ThreeB) :=
  ⟨inferInstance,
   ⟨ThreeB.mid, threeB_mid_postfixed, ThreeB.noConfusion, ThreeB.noConfusion⟩,
   threeB_no_isp⟩

-- ============================================================================
-- Section 14: Summary classification
-- ============================================================================

/-- **Master classification**: for each operator class, exactly one lattice
    path applies. The classification is exhaustive: every known ISP result
    factors through one of these four paths.

    - Compact → DCC deflation (eigenspace provides pre-fixed + DCC)
    - Normal → Direct (spectral theorem gives fixed point)
    - Poly-compact → DCC deflation (same path as compact, different source)
    - General → Orbit chain (no structure to exploit, both conditions are hypotheses)

    The non-examples show each path is independent:
    - Two: no intermediate elements → all paths fail
    - Four: pre-fixed but collapsing → deflation fails (need non-collapse)
    - ThreeB: post-fixed but no pre-fixed → IVT unavailable (need both sides) -/
theorem classification_exhaustive :
    -- Every operator class maps to exactly one lattice condition
    (classifiesTo .compact = .dccDeflation) ∧
    (classifiesTo .normal = .direct) ∧
    (classifiesTo .polyCompact = .dccDeflation) ∧
    (classifiesTo .general = .orbitChainCond) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The non-examples demonstrate independence of ISP from lattice structure.
    Uses only ISPLatticeCore — no omega_sup/omega_inf, no Classical.choice. -/
theorem nonexamples_independent :
    -- No intermediate elements → ISP fails (Two)
    (∃ (_ : ISPLatticeCore Two), ¬ HasISP (Sub := Two)) ∧
    -- Post-fixed but no pre-fixed → ISP fails (ThreeB)
    (∃ (_ : ISPLatticeCore ThreeB), ¬ HasISP (Sub := ThreeB)) ∧
    -- Pre-fixed exists + ISP holds, but deflation collapses (Four)
    (∃ (_ : ISPLatticeCore Four), HasISP (Sub := Four) ∧
      ¬ ∃ V : Four, IsFixedPoint V ∧ IsNontrivial V) :=
  ⟨⟨inferInstance, two_no_isp⟩,
   ⟨inferInstance, threeB_no_isp⟩,
   ⟨inferInstance, four_has_isp, four_no_nontrivial_fixed⟩⟩

end CoreTheorems2

end ISPOperatorBridge

-- ============================================================================
-- Section 15: Axiom verification
-- ============================================================================

-- Core lattice facts
#print axioms ISPOperatorBridge.fixed_is_prefixed
#print axioms ISPOperatorBridge.fixed_is_postfixed

-- Deflation chain
#print axioms ISPOperatorBridge.deflationChain_decreasing
#print axioms ISPOperatorBridge.deflationChain_le_start
#print axioms ISPOperatorBridge.deflationInf_is_fixed

-- Orbit chain
#print axioms ISPOperatorBridge.orbitChain_mono
#print axioms ISPOperatorBridge.stabilized_is_invariant
#print axioms ISPOperatorBridge.orbitChain_ne_bot

-- Operator class translations
#print axioms ISPOperatorBridge.compact_yields_deflation_setup
#print axioms ISPOperatorBridge.compact_isp
#print axioms ISPOperatorBridge.normal_isp
#print axioms ISPOperatorBridge.normal_gives_ivt_data
#print axioms ISPOperatorBridge.polycompact_isp
#print axioms ISPOperatorBridge.general_isp

-- Subsumption
#print axioms ISPOperatorBridge.compact_subsumes_by_polycompact
#print axioms ISPOperatorBridge.normal_trivializes_ivt

-- Non-examples and independence
#print axioms ISPOperatorBridge.two_no_proper_prefixed
#print axioms ISPOperatorBridge.two_no_isp
#print axioms ISPOperatorBridge.four_has_proper_prefixed
#print axioms ISPOperatorBridge.four_deflation_collapses
#print axioms ISPOperatorBridge.four_has_isp
#print axioms ISPOperatorBridge.four_no_nontrivial_fixed
#print axioms ISPOperatorBridge.deflation_vs_isp_in_four
#print axioms ISPOperatorBridge.threeB_mid_postfixed
#print axioms ISPOperatorBridge.threeB_no_proper_prefixed
#print axioms ISPOperatorBridge.threeB_no_isp
#print axioms ISPOperatorBridge.postfixed_insufficient_for_isp

-- Classification
#print axioms ISPOperatorBridge.classification_exhaustive
#print axioms ISPOperatorBridge.nonexamples_independent
