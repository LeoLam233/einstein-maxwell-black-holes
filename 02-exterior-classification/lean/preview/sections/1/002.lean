import C30RSeatSpin.OriginalPhysicalTheSameNativeKerrNewmanReverseWitnessRetainsItsLiteralCofinalCut
import C30RSeatSpin.OriginalPhysicalTheSameNativeMajumdarPapapetrouReverseWitnessRetainsItsLiteralCofinalCut

/-! The original compact-with-finitely-many-AF-ends hypothesis is
recorded on the same embedded cut in each direction. This file does not
change the provisional target or infer a cofinal truncation from bare
coverage at the lower chart bounds. The reverse direction is discharged
by the original physical model witnesses, now with their real cuts.
The only remaining premise of the assembly theorem is the forward
classification on exactly the manuscript's actual marked cover. -/
namespace EMClassification
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false

universe u v

def LiteralC30ROriginalForwardCutStatement : Prop :=
  ∀ (M : Type u) (S : Type v) [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    (H : ClassificationInput (M:=M) (S:=S)),
    H.HasOneOriginalClosedPhysicalAFDecomposition → ExteriorClassificationConclusion H

def LiteralC30ROriginalReverseCutStatement : Prop :=
  (∀ p : KNParameters, ∃ A : AmbientRealization,
      A.hasInnerEndCount 1 ∧ A.readsKN p ∧ A.hasLiteralC30ROriginalCompactCut) ∧
  ∀ k : ℕ, 2≤k → ∀ P : MPCenters k, ∃ A : AmbientRealization,
      A.hasInnerEndCount k ∧ A.readsMP P ∧ A.hasLiteralC30ROriginalCompactCut

def LiteralC30RPublishedClassificationWithOriginalCuts : Prop :=
  LiteralC30ROriginalForwardCutStatement.{u,v} ∧ LiteralC30ROriginalReverseCutStatement

theorem actual_C30R_reverse_realization_on_the_same_original_ambient_with_the_late_compact_cut :
    LiteralC30ROriginalReverseCutStatement :=
  ⟨KNConverse.kn_actual_admissible_dyonic_parameters_realize_published_one_inner_end_on_the_same_original_compact_cut,
    MPCenters.mp_actual_original_positive_distinct_centers_realize_the_published_branch_on_its_same_original_compact_cut⟩

theorem actual_C30R_the_literally_marked_original_forward_core_and_the_existing_native_reverse_witnesses_assemble_the_published_original_cut_target
    (forward : ∀(M : Type u)(S : Type v)[TopologicalSpace M][TopologicalSpace S]
      [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
      [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
      (H : ClassificationInput (M:=M) (S:=S)),
      H.OriginalMarkedCofinalCore → ExteriorClassificationConclusion H) :
    LiteralC30RPublishedClassificationWithOriginalCuts.{u,v} := by
  refine ⟨?_,actual_C30R_reverse_realization_on_the_same_original_ambient_with_the_late_compact_cut⟩
  intro M S topM topS chartsM chartsS mM mS H original
  exact forward M S H
    ((H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core).1 original)

#print axioms actual_C30R_reverse_realization_on_the_same_original_ambient_with_the_late_compact_cut
#print axioms actual_C30R_the_literally_marked_original_forward_core_and_the_existing_native_reverse_witnesses_assemble_the_published_original_cut_target
end
end EMClassification
