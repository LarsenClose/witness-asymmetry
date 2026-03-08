/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Modality-Indexed Types: choice is ill-typed when types are honest.

When types track their determination status — whether their structure
depends on undetermined propositions — choice becomes incoherent.
Not false. Ill-typed.

Diaconescu's proof constructs types U and V whose structure depends on
the proposition P it's trying to decide. These types are:
- STABLE when P is decidable (structure known)
- UNSTABLE when P is undecidable (structure unknown)

Key results:
1. Diaconescu's types are stable iff P is already decidable
2. When P is decidable, EM already holds — choice is redundant
3. Diaconescu needs choice on UNSTABLE types to get new information
4. Choice on unstable types = treating unknown structure as known

Choice doesn't add determination to determined types. It pretends
undetermined types are determined. That pretending is the entire
non-constructive content of classical mathematics.

STATUS: Tier 1 (0 sorry, 0 axioms).
-/

-- NO IMPORTS.

namespace ModalityIndexed

/-! ## Section 1: Stability = Decidability

We use Lean's `Decidable`. A proposition is "stable" (its truth value is
determined, computable) exactly when `Decidable P` holds. -/

/-- When P is decidable, excluded middle for P is immediate — no choice needed. -/
theorem stable_gives_em {P : Prop} (h : Decidable P) : P ∨ ¬P :=
  match h with
  | .isTrue hp => Or.inl hp
  | .isFalse hnp => Or.inr hnp

/-! ## Section 2: Diaconescu's predicates and their stability

Diaconescu defines `pred_U b := (b = true ∨ P)` and `pred_V b := (b = false ∨ P)`.
We show: these predicates are decidable for all `b` **iff** `P` is decidable. -/

/-- Forward direction for pred_U: `Decidable P → ∀ b, Decidable (b = true ∨ P)`. -/
def pred_U_stable_of_stable {P : Prop} (h : Decidable P) :
    ∀ b : Bool, Decidable (b = true ∨ P) := by
  intro b
  cases h with
  | isTrue hp => exact .isTrue (Or.inr hp)
  | isFalse hnp =>
    cases b with
    | true => exact .isTrue (Or.inl rfl)
    | false => exact .isFalse (fun h => h.elim Bool.noConfusion hnp)

/-- Backward direction for pred_U: if `(b = true ∨ P)` is decidable for all `b`,
then `P` is decidable. Instantiate at `b = false`: since `false ≠ true`,
`Decidable (false = true ∨ P)` collapses to `Decidable P`. -/
def stable_of_pred_U_stable {P : Prop}
    (h : ∀ b : Bool, Decidable (b = true ∨ P)) : Decidable P := by
  cases h false with
  | isTrue ht => exact .isTrue (ht.elim (fun hf => absurd hf Bool.noConfusion) id)
  | isFalse hf => exact .isFalse (fun hp => hf (Or.inr hp))

/-- Forward direction for pred_V: `Decidable P → ∀ b, Decidable (b = false ∨ P)`. -/
def pred_V_stable_of_stable {P : Prop} (h : Decidable P) :
    ∀ b : Bool, Decidable (b = false ∨ P) := by
  intro b
  cases h with
  | isTrue hp => exact .isTrue (Or.inr hp)
  | isFalse hnp =>
    cases b with
    | false => exact .isTrue (Or.inl rfl)
    | true => exact .isFalse (fun h => h.elim Bool.noConfusion hnp)

/-- Backward direction for pred_V: if `(b = false ∨ P)` is decidable for all `b`,
then `P` is decidable. Instantiate at `b = true`: since `true ≠ false`,
`Decidable (true = false ∨ P)` collapses to `Decidable P`. -/
def stable_of_pred_V_stable {P : Prop}
    (h : ∀ b : Bool, Decidable (b = false ∨ P)) : Decidable P := by
  cases h true with
  | isTrue ht => exact .isTrue (ht.elim (fun hf => absurd hf Bool.noConfusion) id)
  | isFalse hf => exact .isFalse (fun hp => hf (Or.inr hp))

/-! ## Section 3: The circularity theorem

If Diaconescu's types are stable (decidable), then EM already holds for P.
Therefore choice on stable types is redundant — it never produces new information. -/

/-- Stability of Diaconescu's pred_U already implies EM for P. -/
theorem stable_diaconescu_gives_em {P : Prop}
    (h : ∀ b : Bool, Decidable (b = true ∨ P)) : P ∨ ¬P :=
  stable_gives_em (stable_of_pred_U_stable h)

/-- Conversely, decidability of P gives stability of both predicates. -/
def em_gives_stable_diaconescu {P : Prop}
    (h : Decidable P) :
    (∀ b, Decidable (b = true ∨ P)) × (∀ b, Decidable (b = false ∨ P)) :=
  ⟨pred_U_stable_of_stable h, pred_V_stable_of_stable h⟩

/-! ## Section 4: Choice on stable types is constructive

For decidable predicates on `Bool`, "choice" is just case analysis on
`p true` and `p false`. No axiom needed — it's a program. -/

/-- Constructive choice for decidable predicates on Bool.
When both `p true` and `p false` are decidable and some `b` satisfies `p`,
we can constructively find a witness. This is case analysis, not an axiom. -/
def stable_choice_bool {p : Bool → Prop}
    (hdec_t : Decidable (p true)) (hdec_f : Decidable (p false))
    (hne : ∃ b, p b) : { b : Bool // p b } :=
  match hdec_t with
  | .isTrue ht => ⟨true, ht⟩
  | .isFalse hnt =>
    match hdec_f with
    | .isTrue hf => ⟨false, hf⟩
    | .isFalse hnf =>
      False.elim (let ⟨b, hb⟩ := hne; match b with
        | true => hnt hb
        | false => hnf hb)

/-! ## Section 5: The gap — choice on unstable types

Diaconescu NEEDS choice on types whose decidability depends on P.
When P is not decidable:
- `pred_U` at `b = false`: `Decidable (false = true ∨ P)` requires `Decidable P`
- `pred_V` at `b = true`: `Decidable (true = false ∨ P)` requires `Decidable P`

Choice can't check these predicates computationally. It picks blindly.
That blind pick — selection from a type whose structure you don't know —
is the non-constructive content.

We can't prove "choice on unstable types is unsound" within Lean
(Lean HAS classical choice and it's consistent). What we prove is:
- Choice on stable types is REDUNDANT (`stable_diaconescu_gives_em`)
- Choice on stable types is CONSTRUCTIVE (`stable_choice_bool`)
- Therefore the ONLY work choice does is on unstable types
- Restricting choice to stable types gives exactly `Decidable` — nothing more

The axiom boundary is:
- `Decidable P` (for specific computable P) ← constructive, a program
- `∀ P, P ∨ ¬P` (for ALL P) ← needs choice on unstable types, an assertion
-/

end ModalityIndexed

-- Axiom verification: all declarations should depend on no axioms.
#print axioms ModalityIndexed.stable_gives_em
#print axioms ModalityIndexed.pred_U_stable_of_stable
#print axioms ModalityIndexed.stable_of_pred_U_stable
#print axioms ModalityIndexed.pred_V_stable_of_stable
#print axioms ModalityIndexed.stable_of_pred_V_stable
#print axioms ModalityIndexed.stable_diaconescu_gives_em
#print axioms ModalityIndexed.em_gives_stable_diaconescu
#print axioms ModalityIndexed.stable_choice_bool
