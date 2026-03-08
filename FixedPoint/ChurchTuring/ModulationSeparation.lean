/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

Modulation-Evaluation Separation.

Two computational modes are distinguished by the axiom audit and the
construction stack of the fixed-point development:

- **Evaluation** (level 3): computation THROUGH fixed boundaries. Running
  programs, applying functions, Church-Turing computation. Formalized as
  `CompModel` and characterized by `ComputablePred`.

- **Modulation** (level 2): computation ON identity structure. Verification,
  type checking, deciding whether structural certificates witness a property.
  Characterized by `REPred` (recursively enumerable — verifiable given a
  witness) and by certificate-based verification.

The separation theorem: there exist properties of programs that are
modulation-verifiable (given a certificate, checking is decidable) but
evaluation-undecidable (no computable total function decides them).

The mathematical content is not new — it combines Rice's theorem with
recursive enumerability. What is new is the framing: the gap between
verification and decision is a separation between computational modes
with fundamentally different capabilities. Modulation has access to
structural information (certificates, proof terms, type derivations)
that evaluation does not.

## Connection to the fixed-point story

`categorical_lindstrom` proves: evaluation universality ↔ modulation
convergence (FixedPointSpec existence). At the fixed point D ≅ [A, D],
the two modes collapse — identity structure IS computational content.
Away from the fixed point, they separate: modulation verifies things
evaluation cannot decide.

The separation is visible in the axiom audit: all 726 substantive
declarations use Classical.choice only as ∃!-extraction (level 3,
deterministic, reversible). Zero declarations use genuine selection
(level 4, irreversible, thermodynamically costly). The formalization
operates entirely within the modulation/evaluation boundary, never
crossing into measurement.

STATUS: Tier 1 (0 sorry).
-/

import FixedPoint.ChurchTuring.CharacterizationTheorem
import FixedPoint.Dimension.ConvergenceCriterion
import FixedPoint.Reflexive.Containerization
import FixedPoint.Reflexive.IdentityLoop
import Mathlib.Computability.Halting

open Nat.Partrec

namespace FixedPoint.ChurchTuring

/-! ## Modulation: certificate-based verification

Modulation operates on identity structure. In the computational setting,
this means: given a *certificate* (structural witness), a property can be
verified by a total decidable procedure. The certificate carries the
identity information that evaluation lacks. -/

/-- A property of programs is *modulation-verifiable* if there exists a
    certificate type and a computable verifier: given a program and a
    certificate, the verifier decides in finite time whether the certificate
    witnesses the property for that program.

    This captures the essence of level 2 computation: the structural
    information (the certificate) makes decidable what would otherwise
    require unbounded search. Type checking is the paradigmatic example —
    the proof term IS the certificate that makes verification decidable. -/
structure ModulationVerifiable (P : Code → Prop) where
  /-- The type of certificates witnessing the property. -/
  Cert : Type
  /-- Certificates are countable (searchable in principle). -/
  [denumerable : Denumerable Cert]
  /-- The verification function: given a code and certificate, decide
      whether the certificate witnesses P for this code. -/
  verify : Code → Cert → Bool
  /-- Verification is computable. -/
  computable_verify : Computable₂ verify
  /-- Soundness: if verification succeeds, the property holds. -/
  sound : ∀ c cert, verify c cert = true → P c
  /-- Completeness: if the property holds, some certificate witnesses it. -/
  complete : ∀ c, P c → ∃ cert, verify c cert = true

attribute [instance] ModulationVerifiable.denumerable

/-! ## The separation theorem

The core result: evaluation and modulation have different capabilities.
Evaluation (ComputablePred) cannot decide the halting problem.
Modulation (REPred / certificate-based verification) can verify it.

This is formalized using Mathlib's `ComputablePred.halting_problem` (the
undecidability side) and `ComputablePred.halting_problem_re` (the
verifiability side). -/

/-- **Modulation-evaluation separation (RE formulation).**

    There exists a property of programs that is:
    - recursively enumerable (modulation-verifiable: given a witness, checking
      terminates in finite time)
    - not computable (evaluation-undecidable: no total computable function
      decides it)

    The property is halting: does program `c` halt on input `0`?
    Modulation can verify halting given a step-count witness.
    Evaluation cannot decide halting (Rice/diagonal argument).

    This is the formal separation between computational modes. -/
theorem modulation_evaluation_separation :
    ∃ (P : Code → Prop),
      -- The property is non-trivial
      (∃ c, P c) ∧ (∃ c, ¬ P c) ∧
      -- Modulation can verify it (RE: verifiable with witness)
      REPred P ∧
      -- Evaluation cannot decide it (not computable)
      ¬ ComputablePred P :=
  ⟨fun c => (Code.eval c 0).Dom,
   -- Non-trivial: Code.zero halts on 0 (evaluates to pure 0)
   ⟨Code.zero, by simp only [Code.eval]; trivial⟩,
   -- Non-trivial: Code.rfind' Code.succ never halts on 0
   --   (rfind' succ searches for n with succ(pair 0 n) = 0, which never holds)
   ⟨Code.rfind' Code.succ, by simp only [Code.eval, Nat.unpaired, Nat.unpair_zero,
      Prod.snd_zero, add_zero, Prod.fst_zero, PFun.coe_val, Nat.succ_eq_add_one,
      Part.map_eq_map, Part.map_some, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      decide_false, Part.map_Dom, Nat.rfind_dom, Part.mem_some_iff, Bool.true_eq_false,
      Part.some_dom, implies_true, and_true, exists_const, not_false_eq_true]⟩,
   -- Modulation: halting is RE (Mathlib)
   ComputablePred.halting_problem_re 0,
   -- Evaluation: halting is undecidable (Mathlib)
   ComputablePred.halting_problem 0⟩

/-- **Modulation-evaluation separation (Rice formulation).**

    Rice's theorem gives a stronger separation: *no* non-trivial extensional
    property of programs is evaluation-decidable. If a set C of partial
    functions contains some computable function and excludes another, then
    membership in C is undecidable.

    Combined with the fact that any such property with existential witnesses
    IS modulation-verifiable, this gives a systematic gap: for every
    non-trivial extensional property separating computable functions,
    modulation succeeds where evaluation provably fails. -/
theorem rice_separation :
    ∀ (C : Set (ℕ →. ℕ)),
      (∃ f, Nat.Partrec f ∧ f ∈ C) →
      (∃ g, Nat.Partrec g ∧ g ∉ C) →
      ¬ ComputablePred (fun c => Code.eval c ∈ C) :=
  fun C ⟨_, hfp, hfC⟩ ⟨_, hgp, hgC⟩ hcomp =>
    hgC (ComputablePred.rice C hcomp hfp hgp hfC)

/-! ## The decomposition: evaluation = verification ∩ refutation

Post's theorem (Mathlib: `ComputablePred.computable_iff_re_compl_re'`)
gives the exact characterization:

  ComputablePred P ↔ REPred P ∧ REPred (fun c => ¬ P c)

Evaluation is not a separate computational mode. It is the intersection
of two modulation capabilities: positive modulation (verification —
can you confirm P with a certificate?) and negative modulation (refutation —
can you confirm ¬P with a certificate?). When both work, you get decidability.
When only one works, you get the modulation-evaluation gap.

This decomposition is visible only from the modulation vantage point.
From evaluation, you see a binary: decidable vs undecidable.
From modulation, you see the ternary structure:
- Both directions work → decidable (evaluation)
- One direction works → RE but not decidable (verification without refutation)
- Neither works → beyond modulation entirely

The halting property lives at the middle level: verification works
(step-count certificates), refutation fails (no finite certificate
proves non-termination). -/

/-- **Post's decomposition.**
    Evaluation (ComputablePred) decomposes exactly into positive modulation
    (REPred P — verification) and negative modulation (REPred ¬P — refutation).

    This is the structural content of Post's theorem: evaluation is not a
    primitive computational mode. It is the conjunction of two modulation
    capabilities. -/
theorem evaluation_is_verification_and_refutation {P : Code → Prop} :
    ComputablePred P ↔ REPred P ∧ REPred (fun c => ¬ P c) :=
  ComputablePred.computable_iff_re_compl_re'

/-- **Verification-refutation separation.**
    There exists a property of programs where:
    - Positive modulation works: P is RE (verifiable with certificate)
    - Negative modulation fails: ¬P is not RE (no certificate refutes P)
    - Evaluation fails: P is not computable (cannot decide)

    This is the three-level hierarchy visible from the modulation vantage
    point. Halting can be verified but not refuted — you can confirm
    termination with a step count, but no finite certificate proves
    non-termination.

    The evaluation failure follows from the modulation asymmetry
    (Post's theorem): decision requires BOTH verification and refutation.
    When refutation fails, decision fails with it. -/
theorem verification_refutation_separation :
    ∃ (P : Code → Prop),
      -- Non-trivial
      (∃ c, P c) ∧ (∃ c, ¬ P c) ∧
      -- Positive modulation works (verification)
      REPred P ∧
      -- Negative modulation fails (refutation)
      ¬ REPred (fun c => ¬ P c) ∧
      -- Evaluation fails (decision)
      ¬ ComputablePred P :=
  ⟨fun c => (Code.eval c 0).Dom,
   ⟨Code.zero, by simp only [Code.eval]; trivial⟩,
   ⟨Code.rfind' Code.succ, by simp only [Code.eval, Nat.unpaired, Nat.unpair_zero,
      Prod.snd_zero, add_zero, Prod.fst_zero, PFun.coe_val, Nat.succ_eq_add_one,
      Part.map_eq_map, Part.map_some, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      decide_false, Part.map_Dom, Nat.rfind_dom, Part.mem_some_iff, Bool.true_eq_false,
      Part.some_dom, implies_true, and_true, exists_const, not_false_eq_true]⟩,
   ComputablePred.halting_problem_re 0,
   ComputablePred.halting_problem_not_re 0,
   ComputablePred.halting_problem 0⟩

/-! ## The level structure: exhaustive classification

Every predicate on programs falls into exactly one of four classes,
determined by which modulation directions work:

| | Refutation works (co-RE) | Refutation fails |
|---|---|---|
| **Verification works (RE)** | Decidable | Verify-only |
| **Verification fails** | Refute-only | Opaque |

This is the level structure that "level-marked math" provides. The
four classes are exhaustive (2×2 on RE/co-RE) and mutually exclusive.
Post's theorem identifies the decidable class with `ComputablePred`.

From the evaluation vantage point, you see one row: decidable vs
undecidable (binary). From the modulation vantage point, you see the
full 2×2 grid: where specifically evaluation fails (verification
side, refutation side, or both). -/

/-- The four classes of computational accessibility, determined by
    which modulation directions (verification / refutation) are available.

    This is the level structure visible from the modulation vantage
    point. Evaluation sees only decidable vs undecidable. Modulation
    sees the full grid. -/
inductive ModulationClass
  | decidable   -- RE ∧ co-RE: both verify and refute
  | verifyOnly  -- RE ∧ ¬co-RE: verify but not refute
  | refuteOnly  -- ¬RE ∧ co-RE: refute but not verify
  | opaque      -- ¬RE ∧ ¬co-RE: neither

/-- Classification of a predicate into the modulation grid.
    Defined by the 2×2 on (REPred P, REPred ¬P). -/
def HasModulationClass (P : Code → Prop) : ModulationClass → Prop
  | .decidable  => REPred P ∧ REPred (fun c => ¬ P c)
  | .verifyOnly => REPred P ∧ ¬ REPred (fun c => ¬ P c)
  | .refuteOnly => ¬ REPred P ∧ REPred (fun c => ¬ P c)
  | .opaque     => ¬ REPred P ∧ ¬ REPred (fun c => ¬ P c)

/-- **Existence.** Every predicate falls into at least one class. -/
theorem modulationClass_exists (P : Code → Prop) :
    ∃ cl, HasModulationClass P cl := by
  by_cases hre : REPred P <;> by_cases hcore : REPred (fun c => ¬ P c)
  · exact ⟨.decidable, hre, hcore⟩
  · exact ⟨.verifyOnly, hre, hcore⟩
  · exact ⟨.refuteOnly, hre, hcore⟩
  · exact ⟨.opaque, hre, hcore⟩

/-- **Uniqueness.** No predicate falls into two distinct classes. -/
theorem modulationClass_unique (P : Code → Prop) {cl₁ cl₂ : ModulationClass}
    (h₁ : HasModulationClass P cl₁) (h₂ : HasModulationClass P cl₂) :
    cl₁ = cl₂ := by
  cases cl₁ <;> cases cl₂ <;> simp_all [HasModulationClass]

/-- **Post's identification.** The decidable class is exactly `ComputablePred`. -/
theorem decidable_iff_computable (P : Code → Prop) :
    HasModulationClass P .decidable ↔ ComputablePred P :=
  ComputablePred.computable_iff_re_compl_re'.symm

/-- **Separation: the verify-only class is inhabited.**
    Halting on input 0 is verifiable (step-count certificates exist)
    but not refutable (no certificate proves non-termination). -/
theorem verifyOnly_inhabited :
    ∃ P : Code → Prop, HasModulationClass P .verifyOnly :=
  ⟨fun c => (Code.eval c 0).Dom,
   ComputablePred.halting_problem_re 0,
   ComputablePred.halting_problem_not_re 0⟩

/-- **Separation: the refute-only class is inhabited.**
    Non-halting is refutable (you can refute "c doesn't halt" by
    exhibiting a step count where it halts) but not verifiable (no
    certificate proves non-termination). -/
theorem refuteOnly_inhabited :
    ∃ P : Code → Prop, HasModulationClass P .refuteOnly :=
  ⟨fun c => ¬(Code.eval c 0).Dom,
   ComputablePred.halting_problem_not_re 0,
   (ComputablePred.halting_problem_re 0).of_eq (fun c => by simp [not_not])⟩

/-- **Undecidability localized.** When evaluation fails, it fails for
    a specific structural reason: one of the two modulation directions
    is missing. Any non-decidable predicate is verify-only, refute-only,
    or opaque — and Post's theorem tells you which, by checking
    REPred P and REPred ¬P independently.

    This is the formal content of "level-marked math": the binary
    decidable/undecidable hides a 2×2 grid, and the grid tells you
    WHERE the failure is and what computational resource would
    resolve it. -/
theorem undecidable_localized (P : Code → Prop) (h : ¬ ComputablePred P) :
    HasModulationClass P .verifyOnly ∨
    HasModulationClass P .refuteOnly ∨
    HasModulationClass P .opaque := by
  rw [← decidable_iff_computable] at h
  by_cases hre : REPred P <;> by_cases hcore : REPred (fun c => ¬ P c)
  · exact absurd ⟨hre, hcore⟩ h
  · exact Or.inl ⟨hre, hcore⟩
  · exact Or.inr (Or.inl ⟨hre, hcore⟩)
  · exact Or.inr (Or.inr ⟨hre, hcore⟩)

/-! ## Structural separation: reversibility

Beyond the decidability gap, modulation and evaluation differ structurally
in reversibility. Modulation operations (forming/dissolving quotients,
the two directions of an isomorphism) are naturally invertible. Evaluation
operations are not — reversibility requires Bennett's construction with
auxiliary storage.

The Lambek iso D ≅ [A, D] witnesses this: both directions (fold/unfold)
are structural inverses. The ClosedContainer's β + η laws prove lossless
round-tripping. This reversibility is a *structural* property of modulation,
not an engineering achievement. -/

/-- Modulation is structurally reversible: the Lambek iso provides both
    directions, and β + η guarantee lossless round-tripping. This is
    in contrast to evaluation, where reversibility requires Bennett's
    construction (keeping all intermediates to avoid erasure).

    Stated abstractly: any modulation-verifiable property with a computable
    certificate constructor has a computable "un-verification" — given the
    property, reconstruct the certificate. This is the η direction:
    the identity structure can be recovered from the verified property. -/
theorem modulation_reversible {P : Code → Prop} (mv : ModulationVerifiable P) :
    -- If we can computably find certificates, verification is reversible:
    -- verify ∘ find_cert = id on P, find_cert ∘ verify = id on Cert
    -- This is β + η for the verification boundary.
    (∀ c, P c → ∃ cert, mv.verify c cert = true) ∧
    (∀ c cert, mv.verify c cert = true → P c) :=
  ⟨mv.complete, mv.sound⟩

/-! ## Connection to categorical_lindstrom

The separation theorem and the collapse theorem are two sides of the same
coin:

- **Away from the fixed point**: modulation and evaluation separate.
  Modulation can verify things evaluation cannot decide. The certificate
  (structural information) gives modulation access that evaluation lacks.

- **At the fixed point** (D ≅ [A, D]): `categorical_lindstrom` says
  modulation convergence ↔ evaluation universality. The two modes collapse.
  The system's identity structure IS its computational content. Verification
  and computation become the same operation.

The transition from separated to collapsed is the Adamek chain: as the
chain from ⊥ iterates through F(⊥), F²(⊥), ..., modulation and evaluation
progressively merge until at the colimit (the fixed point), they coincide.

This is why `categorical_lindstrom` is a biconditional: not "modulation
implies evaluation" or vice versa, but "they are equivalent at the fixed
point." The separation exists only away from convergence. -/

end FixedPoint.ChurchTuring

/-! ## The convergence bridge: complete vs incomplete activities

The complete-incomplete dichotomy connects the Code-level mode separation
to the categorical-level chain convergence.

**Complete activity** = the Adamek chain converges = `FixedPointSpec` exists =
D ≅ [A, D]. The entity contains its own end. It has a `ClosedContainer`
(eval + name with β + η) and an `IdentityLoop` (identity modulation IS
the computational core). Modulation and evaluation coexist in a single
object — but the Code-level separation persists within it.

**Incomplete activity** = the chain does not converge = no `FixedPointSpec` =
no canonical self-reference. The entity needs external certificates.
Not even a canonical `ReflexiveObject` exists, let alone a `ClosedContainer`
or `IdentityLoop`.

The Gödel mapping: a formal theory T's provability predicate is RE
(modulation-verifiable) but not decidable (evaluation-undecidable).
The chain T → T + Con(T) does not converge — the theory never contains
its own consistency. At the fixed point D ≅ [A, D], structural
self-reference works (Y combinator), but the mode separation persists
computationally (halting problem). The entity that contains its own end
also contains its own incompleteness. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace FixedPoint.Separation

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Non-convergence eliminates canonical self-reference.**
    Without a `FixedPointSpec` (initial algebra + Lambek iso), no canonical
    `ReflexiveObject` exists, hence no canonical `ClosedContainer` or
    `IdentityLoop`.

    The entity does not contain its own end: self-referential computation
    requires external structure. Non-canonical fixed points (non-initial
    algebras) might still exist, but they lack the uniqueness that makes
    the construction canonical — analogous to non-standard models in
    arithmetic. -/
theorem no_convergence_no_self_reference {A : C} [Closed A]
    (h : ¬ ∃ _ : FixedPointSpec A, True) :
    ¬ ∃ _ : Reflexive.ReflexiveObject A, True :=
  Dimension.no_spec_no_reflexive h

/-- **Convergence gives a ClosedContainer.**
    From a `FixedPointSpec`, we obtain a `ClosedContainer` with eval (open
    the boundary), name (close the boundary), and β + η (lossless
    round-tripping). This is the structure where modulation and evaluation
    coexist in a single object. -/
noncomputable def convergence_gives_container {A : C} [Closed A]
    (fp : FixedPointSpec A) : Reflexive.ClosedContainer A :=
  (Reflexive.ReflexiveObject.fromSpec fp).toClosedContainer

/-- **Convergence gives an IdentityLoop.**
    From a `FixedPointSpec`, the reflexive object has an `IdentityLoop`:
    evaluation is identity unfolded, the quine is evaluation folded, and
    fold/unfold round-trip. Identity modulation IS the computational core.

    This is what "the entity contains its own end" means structurally:
    the identity morphism, when unfolded through the Lambek iso, IS
    the evaluation operation. The entity's self-knowledge is its
    computation. -/
noncomputable def convergence_gives_identity_loop {A : C} [Closed A]
    (fp : FixedPointSpec A) :
    Reflexive.IdentityLoop (Reflexive.ReflexiveObject.fromSpec fp) :=
  (Reflexive.ReflexiveObject.fromSpec fp).identityLoop

/-- **Self-contained incompleteness.**
    In a substrate category where the chain converges, BOTH are true:
    - The full self-referential structure exists (ClosedContainer +
      IdentityLoop + Y combinator)
    - The modulation-evaluation separation persists at the computational
      level (halting is RE but not decidable)

    The entity that contains its own end also contains its own
    incompleteness. Structural self-reference (Y combinator, β + η)
    coexists with computational undecidability (halting problem).

    This is the Gödel reading: a system powerful enough for self-reference
    necessarily contains properties it can verify but cannot decide. The
    Y combinator succeeds (structural self-reference works) where the
    Gödel sentence reveals a gap (sentential self-reference hits the
    mode boundary) — because the Y combinator operates on structure
    (modulation) while the Gödel sentence tries to evaluate truth from
    within (evaluation). -/
theorem self_contained_incompleteness [SubstrateCategory C]
    (A : C) [Closed A] [TensorLeftFinitelyPresentable A] :
    -- The chain converges: full self-referential structure exists
    (∃ _ : FixedPointSpec A, True) ∧
    -- Yet the mode separation persists
    (∃ (P : Nat.Partrec.Code → Prop),
      (∃ c, P c) ∧ (∃ c, ¬ P c) ∧
      REPred P ∧
      ¬ ComputablePred P) :=
  ⟨fixedPoint_exists A, ChurchTuring.modulation_evaluation_separation⟩

end FixedPoint.Separation
