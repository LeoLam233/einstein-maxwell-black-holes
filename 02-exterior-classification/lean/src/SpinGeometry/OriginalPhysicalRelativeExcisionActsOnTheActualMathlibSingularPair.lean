import C30RSeatSpin.OriginalPhysicalRelativeSingularSecondClassesExciseTheSameClosedInteriorSet
import C30RSeatSpin.OriginalPhysicalSingularCochainRespectsTheOriginalCollarDeformation

/-! The actual stock singular pair and its actual degree-two complex
receive the relative closed-set excision statement without replacing
the original carrier, coefficient field, boundaries, or cut sphere. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set CategoryTheory Limits
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

private abbrev physicalRelativeCoefficient : ModuleCat.{u} (ZMod 2) := ModuleCat.of _ (ULift.{u} (ZMod 2))
private abbrev physicalRelativeComplex (B : Set X) : ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ :=
  (originalStockSingularPair B).chainComplex physicalRelativeCoefficient

private theorem originalPhysicalRelativeDel2_reads (B : Set X) (x : NativeRelativeChain B 2) :
    ((physicalRelativeComplex B).d 2 1).hom (originalRelativeChainToMathlib B 2 x)=
      originalRelativeChainToMathlib B 1 (nativeRelativeDel2 B x) :=
  (pinnedOriginalChainProof% relativeStandardDel2) B x

private theorem originalPhysicalRelativeDel3_reads (B : Set X) (x : NativeRelativeChain B 3) :
    ((physicalRelativeComplex B).d 3 2).hom (originalRelativeChainToMathlib B 3 x)=
      originalRelativeChainToMathlib B 2 (nativeRelativeDel3 B x) :=
  (pinnedOriginalChainProof% relativeStandardDel3) B x

theorem actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact
    (B : Set X) :
    IsZero (originalRelativeSingularH2 B) ↔
      (nativeRelativeDel2 B).ker≤(nativeRelativeDel3 B).range := by
  constructor
  · exact original_native_relative_two_exact_of_original_stock_singular_homology_zero B
  · intro h
    let T := physicalRelativeComplex B
    apply (HomologicalComplex.exactAt_iff_isZero_homology T 2).mp
    apply (HomologicalComplex.exactAt_iff' T 3 2 1
      ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl))
      ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))).mpr
    apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    apply le_antisymm
    · rintro x ⟨w,rfl⟩
      obtain ⟨v,rfl⟩:=(originalRelativeChainToMathlib B 3).surjective w
      change (T.d 2 1).hom ((T.d 3 2).hom (originalRelativeChainToMathlib B 3 v))=0
      rw [originalPhysicalRelativeDel3_reads,originalPhysicalRelativeDel2_reads,nativeRelativeDel2_del3,map_zero]
    · intro x hx
      obtain ⟨v,rfl⟩:=(originalRelativeChainToMathlib B 2).surjective x
      change (T.d 2 1).hom (originalRelativeChainToMathlib B 2 v)=0 at hx
      rw [originalPhysicalRelativeDel2_reads,←map_zero (originalRelativeChainToMathlib B 1)] at hx
      have h' : v∈(nativeRelativeDel2 B).ker := (originalRelativeChainToMathlib B 1).injective hx
      obtain ⟨k,hk⟩:=h h'
      refine ⟨originalRelativeChainToMathlib B 3 k,?_⟩
      change (T.d 3 2).hom (originalRelativeChainToMathlib B 3 k)=originalRelativeChainToMathlib B 2 v
      rw [originalPhysicalRelativeDel3_reads]
      exact congrArg (originalRelativeChainToMathlib B 2) hk

theorem the_same_actual_mod_two_relative_singular_second_homology_vanishes_before_excision_if_and_only_if_after_excision
    (B Z : Set X) (closed : IsClosed Z) (within : Z⊆interior B) :
    IsZero (originalRelativeSingularH2 B) ↔
      IsZero (originalRelativeSingularH2 (Subtype.val ⁻¹' B : Set (Zᶜ : Set X))) := by
  rw [actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact,
    actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact]
  exact excising_a_closed_subspace_inside_the_true_relative_region_preserves_actual_mod_two_singular_second_exactness B Z closed within

#print axioms actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact
#print axioms the_same_actual_mod_two_relative_singular_second_homology_vanishes_before_excision_if_and_only_if_after_excision
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
