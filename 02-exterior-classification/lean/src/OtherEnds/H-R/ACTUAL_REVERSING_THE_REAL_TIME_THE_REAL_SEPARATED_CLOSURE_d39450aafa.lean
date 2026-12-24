import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ORDINARY_PAST_ALTERNATIVE_HAS_ITS_OWN_COMPACT_REVERSED_PHASE_FAMILY_AND_COMPLETE_TRUE_NATIVE_GENERATORS_WITH_UNCHANGED_PHYSICAL_BASE_R4
import TOD6_OTHER_END_ACTUAL_SEPARATED_BOUNDARY_COMPACT_FROM_TRUNCATED_R6
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def projectedSeparatedConnectedCutGerm {X:Type*} [TopologicalSpace X] (D C:Set X) (x:X) (h:x∈D):Set X:=
  OriginalExteriorSideGerm.point '' closure
    {l:OriginalExteriorSideGerm (originalExteriorSideLabels D) | ∃ y∈connectedComponentIn ((Subtype.val:D→X) ⁻¹' C) (⟨x,h⟩:D),l.point=y.val}

private theorem projectedSeparatedConnectedCutGerm_congr {X:Type*} [TopologicalSpace X]
    (D E C:Set X) (x:X) (eq:D=E) (h:x∈D) (h':x∈E):
    projectedSeparatedConnectedCutGerm D C x h=projectedSeparatedConnectedCutGerm E C x h':=by subst E;rfl

theorem ClassificationInput.other_end_actual_time_reversal_preserves_the_projection_of_the_same_selected_separated_cut_closure_for_the_same_original_cut_point
    (H:ClassificationInput (M:=M) (S:=S)) (x:H.cutInExterior):
    ∃ y:H.horizonTimeReverse.cutInExterior,y.val.val=x.val.val ∧
      (OriginalExteriorSideGerm.point '' closure (H.horizonTimeReverse.otherEndActualSeparatedOriginalCut y.val))=
      (OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x.val)):=by
  let J:=H.horizonTimeReverse
  have hx:x.val.val∈J.outside:=H.horizonTimeReverse_outside.symm ▸ x.val.property
  let y:J.cutInExterior:=⟨⟨x.val.val,hx⟩,x.property⟩
  refine ⟨y,rfl,?_⟩
  exact projectedSeparatedConnectedCutGerm_congr J.outside H.outside (range H.cut.inclusion) x.val.val
    H.horizonTimeReverse_outside hx x.val.property
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_time_reversal_preserves_the_projection_of_the_same_selected_separated_cut_closure_for_the_same_original_cut_point
