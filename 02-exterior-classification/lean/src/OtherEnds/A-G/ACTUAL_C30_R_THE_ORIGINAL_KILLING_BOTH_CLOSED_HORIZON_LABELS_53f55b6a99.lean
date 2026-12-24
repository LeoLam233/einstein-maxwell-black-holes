import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ATLAS_TOPOLOGY_ASSEMBLY
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_PAST_CLOSED_HORIZON_AND_THE_REAL_CHRONOLOGICAL_FUTURE_OF_THE_SELECTED_SATURATED_END_ARE_PRESERVED_BY_EVERY_PHYSICAL_STATIONARY_TIME_WITHOUT_REVERSING_THE_AFFINE_READINGS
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

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]
abbrev originalPhysicalSeparatedDoubleSurface (H:ClassificationInput (M:=M) (S:=S)):Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)):=
  OriginalExteriorSideGerm.point ⁻¹' (H.HplusClosed∩H.HminusClosed)
def originalDoubleKillingLabel (H:ClassificationInput (M:=M) (S:=S))(t:ℝ)(z:H.originalPhysicalSeparatedDoubleSurface):H.originalPhysicalSeparatedDoubleSurface:=
  ⟨H.actualSeparatedStationaryHomeomorph t z.val,H.actual_Hplus_closed_stationary t z.property.1,H.actual_Hminus_closed_stationary t z.property.2⟩
theorem the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
    (H:ClassificationInput (M:=M) (S:=S)):
    Continuous (fun w:ℝ×H.originalPhysicalSeparatedDoubleSurface=>H.originalDoubleKillingLabel w.1 w.2) ∧
    (∀z,H.originalDoubleKillingLabel 0 z=z) ∧
    (∀s t z,H.originalDoubleKillingLabel (t+s) z=H.originalDoubleKillingLabel t (H.originalDoubleKillingLabel s z)) ∧
    ∀t z,(H.originalDoubleKillingLabel t z).val.point=H.flow.eval t z.val.point:=by
  have j:=H.original_exterior_actual_separated_stationary_action_is_jointly_continuous
  refine ⟨?_,?_,?_,fun _ _=>rfl⟩
  · apply Continuous.subtype_mk
    exact j.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · intro z
    apply Subtype.ext
    apply (H.actualSeparatedStationaryHomeomorph 0).injective
    have h:=H.actual_separated_stationary_fixed_time_group_law 0 0 z.val
    rw [zero_add] at h
    exact h.symm
  · intro s t z;apply Subtype.ext
    exact H.actual_separated_stationary_fixed_time_group_law s t z.val
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
