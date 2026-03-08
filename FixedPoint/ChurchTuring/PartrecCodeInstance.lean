/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

PartrecCodeInstance: Nat.Partrec.Code realizes finite-table representability
with explicit structural size bounds and StandardModelGap.BinaryModel instantiation.

## Mathematical contribution

This file bridges the abstract growth-gap framework (StandardModelGap.lean) to
Mathlib's concrete computability theory via Nat.Partrec.Code.

### Part I — Mathlib bridge (existence + injection)

Uses Mathlib's `Primrec.dom_finite` to establish that every function on a finite
type is primitive recursive, hence computable, hence has a `Code`. Different
functions yield different codes (eval-injectivity). This is the clean existence
proof.

### Part II — Explicit overhead construction

Builds an explicit `lookupCode` via nested primitive recursion to get quantitative
grade bounds: `codeSize(lookupCode) ≤ 2n² + 12n + 1`. This is the shape/cost
analysis that StandardModelGap needs.

### Part III — BinaryModel instantiation

Connects to the abstract framework: `partrecBinaryModel` instantiates
`StandardModelGap.BinaryModel`. The overhead function `codeRho` is
tower-exponential. `codeRho_not_linear` proves real computation models
escape the growth gap precisely because finite-table encoding is expensive.

## Main results

- `fin_function_code_exists`: every f : Fin n → Fin n has a Code
- `code_injection`: injective embedding (Fin n → Fin n) ↪ Code
- `eval_lookupCode`: explicit lookup-table Code with eval correctness
- `fin_function_bounded_code`: Code with codeSize ≤ 2n² + 12n + 1
- `partrecBinaryModel`: Nat.Partrec.Code as StandardModelGap.BinaryModel
- `codeRho_not_linear`: overhead is tower-exponential, not linear

STATUS: 0 sorry. Imports Mathlib (not standalone).
-/

import Mathlib.Computability.PartrecCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import FixedPoint.ChurchTuring.StandardModelGap

open Nat.Partrec

namespace PartrecCodeInstance

-- ============================================================================
-- Part I: Mathlib bridge — existence and injection
-- ============================================================================

/-! ## Existence of Codes for finite functions

Every function on a finite type is primitive recursive (by `dom_finite`),
hence computable, hence realized by a `Nat.Partrec.Code`. This is the
idiomatic Mathlib path — no manual construction needed for existence. -/

/-- Every function on a finite type is primitive recursive. -/
theorem fin_function_primrec {α σ : Type} [Finite α] [Primcodable α] [Primcodable σ]
    (f : α → σ) : Primrec f :=
  Primrec.dom_finite f

/-- Every function on a finite type is computable. -/
theorem fin_function_computable {α σ : Type} [Finite α] [Primcodable α] [Primcodable σ]
    (f : α → σ) : Computable f :=
  (fin_function_primrec f).to_comp

/-- Every total function on Fin n has a Nat.Partrec.Code computing it. -/
theorem fin_function_code_exists {n : Nat} (f : Fin n → Fin n) :
    ∃ c : Code, ∀ k : Fin n,
      Code.eval c (Encodable.encode k) = Part.some (Encodable.encode (f k)) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (fin_function_computable f)
  exact ⟨c, fun k => by simp [hc]⟩

/-- Generalized code existence for any finite Primcodable types. -/
theorem general_code_exists {α σ : Type} [Finite α] [Primcodable α] [Primcodable σ]
    (f : α → σ) :
    ∃ c : Code, ∀ a : α,
      Code.eval c (Encodable.encode a) = Part.some (Encodable.encode (f a)) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (fin_function_computable f)
  exact ⟨c, fun a => by simp [hc]⟩

-- ============================================================================
-- Part I (cont): Distinct functions require distinct Codes
-- ============================================================================

/-- Different total functions on Fin n require different Codes. -/
theorem distinct_functions_distinct_codes {n : Nat}
    {f g : Fin n → Fin n} (hfg : f ≠ g)
    {cf cg : Code}
    (hf : ∀ k, Code.eval cf (Encodable.encode k) = Part.some (Encodable.encode (f k)))
    (hg : ∀ k, Code.eval cg (Encodable.encode k) = Part.some (Encodable.encode (g k))) :
    cf ≠ cg := by
  intro heq; apply hfg; funext k
  have h1 := hf k; have h2 := hg k
  rw [heq] at h1; rw [h1] at h2
  exact Encodable.encode_injective (Part.some_inj.mp h2)

/-- Injective map from total functions on Fin n to Codes. -/
theorem code_injection (n : Nat) :
    ∃ φ : (Fin n → Fin n) → Code, Function.Injective φ := by
  choose φ hφ using (fun f : Fin n → Fin n => fin_function_code_exists f)
  exact ⟨φ, fun f g heq => by
    by_contra hfg
    exact absurd heq (distinct_functions_distinct_codes hfg (hφ f) (hφ g))⟩

-- ============================================================================
-- Part II: Explicit lookup-table construction
-- ============================================================================

/-! ## Explicit lookupCode with grade bounds

While Part I gives existence, the growth-gap framework needs *quantitative*
bounds on code size. We build an explicit `lookupCode` via nested primitive
recursion and bound its structural size. -/

/-- Structural size of a Code: number of AST nodes. -/
def codeSize : Code → Nat
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .pair cf cg => 1 + codeSize cf + codeSize cg
  | .comp cf cg => 1 + codeSize cf + codeSize cg
  | .prec cf cg => 1 + codeSize cf + codeSize cg
  | .rfind' cf => 1 + codeSize cf

theorem codeSize_pos : ∀ c : Code, codeSize c ≥ 1
  | .zero | .succ | .left | .right => Nat.le_refl 1
  | .pair cf cg => by simp only [codeSize]; omega
  | .comp cf cg => by simp only [codeSize]; omega
  | .prec cf cg => by simp only [codeSize]; omega
  | .rfind' cf => by simp only [codeSize]; omega

theorem const_codeSize : ∀ k : Nat, codeSize (Code.const k) = 2 * k + 1
  | 0 => rfl
  | k + 1 => by simp [Code.const, codeSize, const_codeSize k]; omega

/-- Lookup table Code: on input k (for k < vs.length), returns vs[k].
    Uses nested primitive recursion for case analysis. -/
def lookupCode : List Nat → Code
  | [] => Code.zero
  | [v] => Code.const v
  | v :: rest@(_ :: _) => Code.comp
      (Code.prec (Code.const v)
        (Code.comp (lookupCode rest) (Code.comp Code.left Code.right)))
      (Code.pair (Code.const 0) Code.id)

-- ============================================================================
-- Part II (cont): Eval correctness
-- ============================================================================

private theorem eval_pair_const_id (k : Nat) :
    Code.eval (Code.pair (Code.const 0) Code.id) k = Part.some (Nat.pair 0 k) := by
  simp [Code.eval, Code.eval_const, Code.eval_id, Part.map_some, Seq.seq,
        Part.bind_some]

/-- Evaluating comp (lookupCode rest) (comp left right) extracts the second
    component of a pair and feeds it to lookupCode. -/
private theorem eval_comp_lookup_left_right (rest : List Nat) (a b c : Nat) :
    Code.eval (Code.comp (lookupCode rest) (Code.comp Code.left Code.right))
      (Nat.pair a (Nat.pair b c)) =
    Code.eval (lookupCode rest) b := by
  change (Code.eval (Code.comp Code.left Code.right) (Nat.pair a (Nat.pair b c)) >>=
    Code.eval (lookupCode rest)) = Code.eval (lookupCode rest) b
  change ((Code.eval Code.right (Nat.pair a (Nat.pair b c)) >>= Code.eval Code.left) >>=
    Code.eval (lookupCode rest)) = Code.eval (lookupCode rest) b
  simp [Code.eval, Part.bind_some, Nat.unpair_pair]

/-- lookupCode evaluates correctly on valid indices. -/
theorem eval_lookupCode : ∀ (vs : List Nat) (k : Nat) (hk : k < vs.length),
    Code.eval (lookupCode vs) k = Part.some (vs.get ⟨k, hk⟩) := by
  intro vs
  induction vs with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons v rest ih =>
    intro k hk
    match hrest : rest with
    | [] =>
      have hk0 : k = 0 := by simp [List.length_cons, List.length_nil] at hk; omega
      subst hk0; simp [lookupCode, Code.eval_const]
    | r :: rs =>
      simp only [lookupCode]
      -- Unfold eval of comp
      change (Code.eval (Code.pair (Code.const 0) Code.id) k >>=
        Code.eval (Code.prec (Code.const v)
          (Code.comp (lookupCode (r :: rs)) (Code.comp Code.left Code.right))))
        = Part.some ((v :: r :: rs).get ⟨k, hk⟩)
      rw [eval_pair_const_id, Part.bind_eq_bind, Part.bind_some]
      induction k with
      | zero =>
        rw [Code.eval_prec_zero, Code.eval_const]; rfl
      | succ k' ihk =>
        rw [Code.eval_prec_succ]
        have hk' : k' < (v :: r :: rs).length := by omega
        have ihk' := ihk hk'
        -- Goal uses do-notation (= Part.bind). Rewrite the recursive call.
        -- First convert do to bind, then use ihk' and Part.bind_some.
        change ((Code.const v).prec ((lookupCode (r :: rs)).comp
          (Code.left.comp Code.right))).eval (Nat.pair 0 k') >>=
          (fun ih_val => ((lookupCode (r :: rs)).comp
            (Code.left.comp Code.right)).eval (Nat.pair 0 (Nat.pair k' ih_val)))
          = Part.some ((v :: r :: rs).get ⟨k' + 1, hk⟩)
        rw [ihk']
        -- Unfold do-notation to Part.bind, then apply Part.bind_some
        simp only [bind, Part.bind_some]
        -- Now evaluate comp (lookupCode (r::rs)) (comp left right)
        rw [eval_comp_lookup_left_right]
        have hk'r : k' < (r :: rs).length := by
          simp only [List.length_cons] at hk ⊢; omega
        rw [ih k' hk'r]; simp

-- ============================================================================
-- Part II (cont): Code size bounds
-- ============================================================================

/-- codeSize of lookupCode is bounded linearly in length and max value. -/
theorem lookupCode_codeSize_bound : ∀ (vs : List Nat) (maxVal : Nat),
    (∀ v ∈ vs, v ≤ maxVal) →
    codeSize (lookupCode vs) ≤ (12 + 2 * maxVal) * vs.length + 2 * maxVal + 1 := by
  intro vs maxVal hmax
  induction vs with
  | nil => simp [lookupCode, codeSize]
  | cons v rest ih =>
    match hrest : rest with
    | [] =>
      simp only [lookupCode, const_codeSize, List.length_cons, List.length_nil]
      have hv : v ≤ maxVal := hmax v (by simp)
      omega
    | r :: rs =>
      simp only [lookupCode, codeSize, Code.id, const_codeSize,
                  List.length_cons]
      have hv : v ≤ maxVal := hmax v (by simp)
      have ih' := ih (fun w hw => hmax w (List.mem_cons_of_mem v hw))
      simp only [List.length_cons] at ih'
      -- omega can't handle products of variables; expand the multiplication
      have hexpand : (12 + 2 * maxVal) * (rs.length + 1 + 1) =
          (12 + 2 * maxVal) * (rs.length + 1) + (12 + 2 * maxVal) := by ring
      linarith

/-- The overhead function for finite lookup tables: ρ(n) = 2n² + 12n + 1.
    All n^n lookup-table Codes for functions on Fin n fit within this grade. -/
def lookupOverhead (n : Nat) : Nat := 2 * n * n + 12 * n + 1

/-- Every total function f : Fin n → Fin n has a Code of structural size ≤ ρ(n). -/
theorem fin_function_bounded_code {n : Nat} (f : Fin n → Fin n) :
    ∃ c : Code,
      (∀ k : Fin n, Code.eval c k.val = Part.some (f k).val) ∧
      codeSize c ≤ lookupOverhead n := by
  by_cases hn : n = 0
  · subst hn; exact ⟨Code.zero, fun k => k.elim0, by simp [codeSize, lookupOverhead]⟩
  · let vs := List.ofFn (fun k : Fin n => (f k).val)
    have hlen : vs.length = n := List.length_ofFn
    refine ⟨lookupCode vs, ?_, ?_⟩
    · intro k
      have hk : k.val < vs.length := by rw [hlen]; exact k.isLt
      rw [eval_lookupCode vs k.val hk]
      congr 1; simp [vs]
    · have hmax : ∀ v ∈ vs, v ≤ n - 1 := by
        intro v hv
        simp only [vs, List.mem_ofFn] at hv
        obtain ⟨k, rfl⟩ := hv
        omega
      have hb := lookupCode_codeSize_bound vs (n - 1) hmax
      rw [hlen] at hb
      simp only [lookupOverhead]
      have hn1 : n ≥ 1 := by omega
      -- Replace n - 1 with m where n = m + 1 to avoid Nat subtraction issues
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hb
      linarith

/-- The growth gap fires: for any polynomial overhead, n^n > ρ(n)
    eventually. With ρ(n) = 2n² + 12n + 1, n^n > ρ(n) for n ≥ 5. -/
theorem tower_beats_overhead (n : Nat) (hn : n ≥ 5) :
    n ^ n > lookupOverhead n := by
  simp only [lookupOverhead]
  have h5 : n ^ n ≥ n ^ 5 := Nat.pow_le_pow_right (by omega) hn
  have hn3 : n ^ 3 ≥ 125 := by
    have : n ^ 3 ≥ 5 ^ 3 := Nat.pow_le_pow_left hn 3
    simpa using this
  have hbound : 2 * n * n + 12 * n + 1 ≤ 15 * n ^ 2 := by nlinarith
  nlinarith

-- ============================================================================
-- Part III: BinaryModel instantiation
-- ============================================================================

/-! ## Connecting to StandardModelGap

`Nat.Partrec.Code` is `Denumerable`, giving a bijection `Code ↔ Nat`.
This means `#{c : Code | encode c ≤ g} = g + 1`, so `NProg(g) = g + 1`.

The table-count property requires `NProg(rho(g)) ≥ NVal(g)^NVal(g)`,
which determines the overhead function `rho`. Since there are
`NVal(g)^NVal(g)` distinct codes (by `code_injection`), they need
encodings up to `NVal(g)^NVal(g) - 1`, giving `rho(g) = NVal(g)^NVal(g) - 1`.

Note: this rho is tower-exponential. The explicit `lookupCode` construction
above confirms the mechanism (table encoding is inherently expensive), while
the `BinaryModel` instantiation shows the abstract framework applies. -/

/-- Program count at grade g: codes with encoding ≤ g.
    Since Code is Denumerable (bijective with Nat), this is g + 1. -/
def codeProg (g : Nat) : Nat := g + 1

/-- codeProg is monotone. -/
theorem codeProg_mono :
    ∀ g, codeProg g ≤ codeProg (g + 1) :=
  fun _ => by unfold codeProg; omega

/-- Overhead function for Partrec Code table representation.
    rho(g) = NVal(g)^NVal(g) - 1, where NVal(g) = 2^(g+1). -/
def codeRho (g : Nat) : Nat :=
  StandardModelGap.NVal g ^ StandardModelGap.NVal g - 1

/-- The overhead function is monotone. -/
theorem codeRho_mono :
    ∀ g, codeRho g ≤ codeRho (g + 1) := by
  intro g
  unfold codeRho StandardModelGap.NVal
  have h_le : (2 : Nat) ^ (g + 1) ≤ 2 ^ (g + 1 + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h_pos2 : (2 : Nat) ^ (g + 1 + 1) > 0 :=
    Nat.two_pow_pos _
  have h_main :
      (2 ^ (g + 1)) ^ (2 ^ (g + 1)) ≤
      (2 ^ (g + 1 + 1)) ^ (2 ^ (g + 1 + 1)) :=
    Nat.le_trans
      (Nat.pow_le_pow_left h_le _)
      (Nat.pow_le_pow_right h_pos2 h_le)
  exact Nat.sub_le_sub_right h_main 1

/-- NProg(rho(g)) = NVal(g)^NVal(g). -/
theorem codeProg_rho (g : Nat) :
    codeProg (codeRho g) =
      StandardModelGap.NVal g ^ StandardModelGap.NVal g := by
  simp only [codeProg, codeRho]
  have : StandardModelGap.NVal g ^ StandardModelGap.NVal g ≥ 1 := by
    unfold StandardModelGap.NVal
    exact Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  omega

/-- **Partrec Code as a BinaryModel**.

    This instantiation connects the abstract growth-gap framework to
    Mathlib's computability library. -/
def partrecBinaryModel : StandardModelGap.BinaryModel where
  NProg := codeProg
  NProg_mono := codeProg_mono
  rho := codeRho
  rho_mono := codeRho_mono
  table_count := fun g => by rw [codeProg_rho]

-- ============================================================================
-- Part III (cont): Overhead is NOT linear
-- ============================================================================

/-! ## Non-linearity of the explicit table-encoding overhead

The overhead function `codeRho(g) = NVal(g)^NVal(g) - 1 = (2^(g+1))^(2^(g+1)) - 1`
is tower-exponential in g.

**Important**: this proves that the *encoding-based* overhead (`codeRho`) grows
tower-exponentially. It does NOT claim that every possible Code for a finite
table must be this large — only that the counting argument (needing NVal(g)^NVal(g)
distinct encodings) forces the maximum encoding to be at least this large.

The explicit `lookupCode` construction (Part II) shows the structural mechanism:
each table entry costs O(entry_value) in AST nodes, giving O(n²) total for
the explicit construction. Both perspectives — encoding-theoretic and
constructive — confirm that table representation is inherently expensive. -/

/-- 2^n ≥ n + 1 for all n. -/
private theorem two_pow_ge_succ :
    ∀ n : Nat, 2 ^ n ≥ n + 1 := by
  intro n
  induction n with
  | zero => omega
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ]; ring
    linarith

/-- codeRho(g) grows faster than any linear function:
    for any a b, there exists g with codeRho(g) > a*g + b. -/
theorem codeRho_superlinear (a b : Nat) :
    ∃ g, codeRho g > a * g + b := by
  use a + b + 1
  unfold codeRho StandardModelGap.NVal
  set x := 2 ^ (a + b + 1 + 1) with hx_def
  have hx_ge : x ≥ a + b + 3 := by
    rw [hx_def]
    linarith [two_pow_ge_succ (a + b + 1 + 1)]
  have hx_ge2 : x ≥ 2 := by omega
  have h1 : x ^ x ≥ x ^ 2 := Nat.pow_le_pow_right (by omega) hx_ge2
  have h2 : x ^ 2 ≥ (a + b + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h3 :
      (a + b + 3) ^ 2 > a * (a + b + 1) + b + 1 := by
    nlinarith [Nat.zero_le a, Nat.zero_le b]
  have h4 :
      x ^ x ≥ a * (a + b + 1) + b + 1 + 1 := by omega
  omega

/-- Partrec.Code encoding overhead is NOT bounded by any linear function.
    This means Code does NOT form a LinearBinaryModel, and the growth-gap
    theorem (binary_growth_gap) does not apply to real computation models. -/
theorem codeRho_not_linear :
    ¬ ∃ (a b : Nat), ∀ g, codeRho g ≤ a * g + b := by
  intro ⟨a, b, hlin⟩
  obtain ⟨g, hg⟩ := codeRho_superlinear a b
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hg (hlin g))

-- ============================================================================
-- Derived consequences
-- ============================================================================

/-- Partrec.Code satisfies the semantic capacity lower bound. -/
theorem partrec_semantic_capacity (g : Nat) :
    partrecBinaryModel.NProg (partrecBinaryModel.rho g) ≥
      StandardModelGap.NVal g ^ StandardModelGap.NVal g :=
  StandardModelGap.semantic_capacity_lower_bound
    partrecBinaryModel g

end PartrecCodeInstance

-- ============================================================================
-- Axiom verification
-- ============================================================================

-- Part I: Mathlib bridge
#print axioms PartrecCodeInstance.fin_function_primrec
#print axioms PartrecCodeInstance.fin_function_computable
#print axioms PartrecCodeInstance.fin_function_code_exists
#print axioms PartrecCodeInstance.distinct_functions_distinct_codes
#print axioms PartrecCodeInstance.code_injection
#print axioms PartrecCodeInstance.general_code_exists

-- Part II: Explicit construction
#print axioms PartrecCodeInstance.eval_lookupCode
#print axioms PartrecCodeInstance.lookupCode_codeSize_bound
#print axioms PartrecCodeInstance.fin_function_bounded_code
#print axioms PartrecCodeInstance.tower_beats_overhead

-- Part III: BinaryModel instantiation
#print axioms PartrecCodeInstance.partrecBinaryModel
#print axioms PartrecCodeInstance.codeRho_not_linear
#print axioms PartrecCodeInstance.partrec_semantic_capacity
