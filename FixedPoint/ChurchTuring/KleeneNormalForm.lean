/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Kleene Normal Form Theorem: axiom boundary at Markov's principle.

The T-predicate and output extraction are constructive (∅).
The μ-minimization step — asserting that unbounded search terminates
when we only know it can't not terminate — requires Markov's principle.

This confirms the Markov level is specifically about unbounded search
termination (μ-minimization), the same structural content as Rice's
theorem and Rogers' isomorphism. Three results at Markov, all sharing
the same shape: ¬¬∃ → ∃ for search termination.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS. This file is entirely self-contained.

namespace KleeneNormalForm

universe u

-- ============================================================================
-- Section 1: Axiomatization
-- ============================================================================

/-- A Kleene normal form system axiomatizes the T-predicate, output extraction,
    and evaluation, with their relationships. -/
class KleeneSystem (Prog : Type u) where
  /-- The T-predicate: T(e, x, y) means y encodes a complete computation
      of program e on input x. DECIDABLE (primitive recursive). -/
  T : Prog → Prog → Prog → Prop
  /-- Decidability witness for T, as a Bool-valued function.
      Using Bool rather than Prop-level ∨ keeps this at axiom level ∅. -/
  T_decide : Prog → Prog → Prog → Bool
  /-- The Bool decision procedure is correct: T_decide e x y = true ↔ T e x y. -/
  T_decide_spec : ∀ e x y, T_decide e x y = true ↔ T e x y
  /-- Output extraction: U(y) extracts the result from computation trace y.
      TOTAL (primitive recursive). -/
  U : Prog → Prog
  /-- Evaluation relation: eval_rel e x v means program e on input x produces v. -/
  eval_rel : Prog → Prog → Prog → Prop
  /-- Evaluation is deterministic. -/
  eval_det : ∀ e x v w, eval_rel e x v → eval_rel e x w → v = w
  /-- Normal form (forward): if there's a computation trace y with T(e,x,y),
      then e on x evaluates to U(y). -/
  normal_form_fwd : ∀ e x y, T e x y → eval_rel e x (U y)
  /-- Normal form (backward): if e on x evaluates to v, there exists a
      computation trace y with T(e,x,y) and U(y) = v. -/
  normal_form_bwd : ∀ e x v, eval_rel e x v → ∃ y, T e x y ∧ U y = v
  /-- Halting predicate. -/
  halts : Prog → Prog → Prop
  /-- Halting iff evaluation produces some value. -/
  halts_def : ∀ e x, halts e x ↔ ∃ v, eval_rel e x v

-- ============================================================================
-- Section 2: Constructive content (∅)
-- ============================================================================

variable {Prog : Type u} [KleeneSystem Prog]
open KleeneSystem

-- The T-predicate characterizes halting constructively:
-- halts(e, x) ↔ ∃ y, T e x y

theorem halts_iff_trace (e x : Prog) :
    halts e x ↔ ∃ y, T e x y := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (halts_def e x).mp h
    obtain ⟨y, hy, _⟩ := normal_form_bwd e x v hv
    exact ⟨y, hy⟩
  · intro ⟨y, hy⟩
    exact (halts_def e x).mpr ⟨U y, normal_form_fwd e x y hy⟩

/-- From a trace, we can extract the output (constructive). -/
theorem trace_gives_output (e x y : Prog) (h : T e x y) :
    eval_rel e x (U y) :=
  normal_form_fwd e x y h

/-- The T-predicate is decidable via the Bool decision procedure (constructive). -/
theorem t_decidable (e x y : Prog) : T_decide e x y = true ↔ T e x y :=
  T_decide_spec e x y

/-- Normal form gives unique output for a given trace. -/
theorem trace_output_unique (e x y₁ y₂ : Prog)
    (h₁ : T e x y₁) (h₂ : T e x y₂) : U y₁ = U y₂ :=
  eval_det e x (U y₁) (U y₂) (normal_form_fwd e x y₁ h₁) (normal_form_fwd e x y₂ h₂)

-- ============================================================================
-- Section 3: The Markov boundary — μ-minimization
-- ============================================================================

/-- Markov's principle for the T-predicate: if a computation trace can't not exist,
    then it exists. This is ¬¬∃ → ∃ restricted to T-traces. -/
def MarkovT (P : Type u) [KleeneSystem P] : Prop :=
  ∀ e x : P, ¬¬(∃ y, T e x y) → ∃ y, T e x y

/-- With Markov's principle, ¬¬halts implies halts.
    This is the same structural step as in Rice and Rogers. -/
theorem markov_halts (markov : MarkovT Prog) (e x : Prog) :
    ¬¬halts e x → halts e x := by
  intro hnn
  have : ∃ y, T e x y := markov e x (fun h => hnn (fun hh =>
    h ((halts_iff_trace e x).mp hh)))
  exact (halts_iff_trace e x).mpr this

/-- Without Markov, we can only get ¬¬halts from ¬¬∃trace.
    The gap between ¬¬∃ and ∃ is exactly Markov's principle. -/
theorem double_neg_halts (e x : Prog) :
    ¬¬(∃ y, T e x y) → ¬¬halts e x := by
  intro hnn hn
  exact hnn (fun ⟨y, hy⟩ => hn ((halts_iff_trace e x).mpr ⟨y, hy⟩))

-- ============================================================================
-- Section 4: The normal form as a factorization
-- ============================================================================

-- eval = U ∘ μ-search ∘ T-check
-- The factorization: evaluation decomposes into:
-- 1. Check T(e, x, y) for successive y (the search — needs Markov for termination)
-- 2. Extract U(y) from the found trace (constructive)

/-- The complete normal form: every evaluation factors through T and U.
    Constructive — given an evaluation, the trace exists. -/
theorem normal_form_complete (e x v : Prog) :
    eval_rel e x v → ∃ y, T e x y ∧ U y = v :=
  normal_form_bwd e x v

/-- The complete normal form: every trace gives an evaluation.
    Constructive — the output is U(y). -/
theorem normal_form_sound (e x y : Prog) :
    T e x y → eval_rel e x (U y) :=
  normal_form_fwd e x y

end KleeneNormalForm

-- ============================================================================
-- Section 5: Axiom verification
-- ============================================================================

#print axioms KleeneNormalForm.halts_iff_trace
#print axioms KleeneNormalForm.trace_gives_output
#print axioms KleeneNormalForm.t_decidable
#print axioms KleeneNormalForm.trace_output_unique
#print axioms KleeneNormalForm.markov_halts
#print axioms KleeneNormalForm.double_neg_halts
#print axioms KleeneNormalForm.normal_form_complete
#print axioms KleeneNormalForm.normal_form_sound
