/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

# R-Mod is a substrate category

This file proves that for any commutative ring R, the category ModuleCat R
of R-modules is locally finitely presentable (LFP), and therefore instantiates
SubstrateCategory. This bridges the abstract fixed-point framework to concrete
algebraic categories used in physics (representation theory, quantum mechanics).

## Main results

- `ModuleCatSubstrate.moduleCat_isLocallyFinitelyPresentable`:
    ModuleCat R is locally finitely presentable (Gabriel-Ulmer, AR 1.11).
- `ModuleCatSubstrate.moduleCat_substrateCat`:
    ModuleCat R is a SubstrateCategory (monoidal closed + LFP).

## Proof strategy

The LFP proof uses the Gabriel-Ulmer characterization
(Adamek-Rosicky Theorem 1.11, Mathlib's `iff_exists_isStrongGenerator`):

  IsCardinalLocallyPresentable C ℵ₀ ↔
    ∃ P, Small P ∧ P.IsStrongGenerator ∧ P ≤ isCardinalPresentable C ℵ₀

We take P = {R} (the free rank-1 module) and show:

1. **Small**: {R} is a singleton up to equality, hence small.

2. **Strong generator**: Every R-module morphism is determined by its action
   on elements (separating), and every mono through which all elements lift
   is an iso (strong). The key tool is that maps R → M biject with elements
   of M via `LinearMap.ringLmapEquivSelf`.

3. **ℵ₀-presentable**: R is finitely presentable because Hom(R, -) ≅ forget,
   and the forgetful functor preserves filtered colimits (Mathlib). More
   precisely: PUnit is ℵ₀-presentable in Type, the free-forgetful adjunction
   transfers this to free(PUnit), and free(PUnit) ≅ R.

## References

* [Adamek, J. and Rosicky, J., *Locally presentable and accessible categories*,
  Cambridge University Press, 1994]
* Gabriel, P. and Ulmer, F., *Lokal präsentierbare Kategorien*, 1971.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.Generator.Preadditive
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Pi
import FixedPoint.Specification.SubstrateIndependent

open CategoryTheory CategoryTheory.Limits Cardinal
open FixedPoint

attribute [instance] fact_isRegular_aleph0

namespace ModuleCatSubstrate

variable (R : Type) [CommRing R]

/-! ### Generator infrastructure -/

/-- The generator property: the singleton {R} (free rank-1 module). -/
def generator : ObjectProperty (ModuleCat.{0} R) :=
  fun M => M = ModuleCat.of R R

/-- For m : M, the R-linear map R → M sending r to r • m.
    This is the key tool: maps from R biject with elements. -/
noncomputable def elementMap (M : ModuleCat.{0} R) (m : M) :
    ModuleCat.of R R ⟶ M :=
  ModuleCat.ofHom ((LinearMap.ringLmapEquivSelf R R M).symm m)

/-! ### Forget functor is ℵ₀-accessible -/

/-- The forgetful functor ModuleCat R → Type preserves filtered colimits,
    hence is ℵ₀-accessible. -/
noncomputable instance forgetAccessible :
    (forget (ModuleCat.{0} R)).IsCardinalAccessible
      (ℵ₀ : Cardinal.{0}) :=
  ⟨fun J _ _ => by
    have : IsFiltered J := isFiltered_of_isCardinalFiltered J ℵ₀
    exact PreservesFilteredColimitsOfSize.preserves_filtered_colimits
      (F := forget (ModuleCat.{0} R)) J⟩

/-! ### Main theorem: R-Mod is LFP -/

/-- **R-Mod is locally finitely presentable** (Gabriel-Ulmer, AR 1.11).

    The free rank-1 module R is a small, strong generator of
    ℵ₀-presentable objects. Combined with cocompleteness (from
    `ModuleCat.hasColimitsOfSize`) and local smallness, this gives LFP. -/
noncomputable instance moduleCat_isLocallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{0} (ModuleCat.{0} R) := by
  change IsCardinalLocallyPresentable (ModuleCat.{0} R) ℵ₀
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨generator R, ?_, ?_, ?_⟩
  -- (1) Small: {R} has exactly one element up to equality
  · exact Small.mk' ⟨fun _ => PUnit.unit,
      fun _ => ⟨ModuleCat.of R R, rfl⟩,
      fun ⟨_, h⟩ => by subst h; rfl, fun _ => rfl⟩
  -- (2) Strong generator: R detects and generates all modules
  · rw [ObjectProperty.isStrongGenerator_iff]
    constructor
    · -- Separating: maps R → M detect morphism equality.
      -- If h ≫ f = h ≫ g for all h : R → M, then f(m) = g(m)
      -- for all m, since maps R → M biject with elements of M.
      rw [Preadditive.isSeparating_iff]
      intro X Y f hf; ext x; change f.hom x = 0
      have h := hf (ModuleCat.of R R) rfl (elementMap R X x)
      have h1 :
          (elementMap R X x ≫ f).hom (1 : R) = f.hom x := by
        simp [elementMap,
          LinearMap.ringLmapEquivSelf_symm_apply, one_smul]
      rw [h] at h1; simpa using h1.symm
    · -- Strong: a mono through which all R-maps lift is an iso.
      -- Since R-maps biject with elements, "all R-maps lift" means
      -- the mono is surjective. Injective + surjective = iso
      -- (ModuleCat is balanced: abelian categories are).
      intro X Y i _ hsurj
      have : Epi i := by
        rw [ModuleCat.epi_iff_surjective]; intro y
        obtain ⟨g, hg⟩ :=
          hsurj (ModuleCat.of R R) rfl (elementMap R Y y)
        exact ⟨(ConcreteCategory.hom g) 1, by
          have := congr_arg
            (fun f => (ConcreteCategory.hom f) (1 : R)) hg
          simp only [ConcreteCategory.comp_apply] at this
          rw [this]; simp [elementMap,
            LinearMap.ringLmapEquivSelf_symm_apply, one_smul]⟩
      exact isIso_of_mono_of_epi i
  -- (3) R is ℵ₀-presentable: Hom(R, -) ≅ forget preserves
  -- filtered colimits. Via the adjunction: PUnit is ℵ₀-presentable
  -- in Type, free(PUnit) inherits this, and free(PUnit) ≅ R.
  · intro M hM; subst hM
    haveI : IsCardinalPresentable PUnit.{1}
        (ℵ₀ : Cardinal.{0}) := by
      rw [Types.isCardinalPresentable_iff]
      exact hasCardinalLT_of_finite _ _ le_rfl
    haveI : IsCardinalPresentable
        (ModuleCat.of R (PUnit.{1} →₀ R))
        (ℵ₀ : Cardinal.{0}) := by
      change IsCardinalPresentable
        ((ModuleCat.free R).obj PUnit.{1}) ℵ₀
      exact (ModuleCat.adj R).isCardinalPresentable_leftAdjoint_obj
        ℵ₀ PUnit.{1}
    exact isCardinalPresentable_of_iso
      (((Finsupp.linearEquivFunOnFinite R R PUnit.{1}).trans
        (LinearEquiv.funUnique PUnit.{1} R R)).toModuleIso) ℵ₀

/-! ### SubstrateCategory instance -/

/-- **ModuleCat R is a substrate category**: monoidal closed (tensor ⊗ᵣ with
    internal hom) and locally finitely presentable.

    This means the full fixed-point pipeline applies: for any closed object
    A in ModuleCat R satisfying TensorLeftFinitelyPresentable, the ihom(A)
    chain converges to an initial algebra with Lambek iso, yielding a
    reflexive object, Y combinator, and dimension stability. -/
noncomputable instance moduleCat_substrateCat :
    SubstrateCategory (ModuleCat.{0} R) where

end ModuleCatSubstrate
