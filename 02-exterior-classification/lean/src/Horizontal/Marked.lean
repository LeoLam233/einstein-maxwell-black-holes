import C30RSeatHorizontalAtlas
import TOD2_FORWARD_KN_ACTUAL_POSITIVE_RESCALE_OF_THE_ORIGINAL_KILLING_CLOCK_PRESERVES_THE_ENTIRE_CLASSIFICATION_INPUT_ITS_EXACT_DOMAIN_AND_EVERY_ORIGINAL_END_WITHOUT_CHANGING_THE_METRIC_OR_FIELD_M84
import integration_tod3.RestActualOriginalPhysicalEndReceipt

namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function StationaryRicci StationaryTransform StationaryPrimitive Tod4 RestHarmonic Recovery
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- One input, one physical rest clock fixed by the original ADM end,
one distinguished-end orientation, and one set of real global
potentials for every original point and every parameter. The normalized
generator is not silently identified with the raw input clock. -/
theorem c30rOriginalADMAllRegularStationaryAtlas (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ D : RestActualOriginalPhysicalEndReceipt H 0,
      let α := D.a⁻¹
      let H' := knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>α • H.T x) ∧ H'.selectedEnd.ι=H.selectedEnd.ι ∧
      H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      (∀ r:ℝ,DInfinity H'.g H'.timeDirection H'.flow H'.selectedEnd.ι r=DInfinity H.g H.timeDirection H.flow H.selectedEnd.ι r) ∧
      ∃ (Q : ActualNormalizedErnstPotentials H') (W : (p:H'.outside)→ActualAffinePhysicalBox H' p),
        C30RPhysicalStationaryAtlas H' Q W := by
  obtain ⟨D⟩ := rest_mass_actual_original_input_has_one_physical_ADM_twist_and_product H 0
  refine ⟨D,?_⟩
  intro α H'
  obtain ⟨g,f,t,e,i,n,dom,allDom⟩ :=
    kn_actual_THE_original_selected_end_original_cut_entire_original_metric_and_entire_original_Maxwell_field_are_unchanged_in_the_normalized_input
      H α (inv_pos.mpr D.a0)
  exact ⟨g,f,t,e,i,n,dom,allDom,c30rAllRegularStationaryAtlas H'⟩

#print axioms c30rOriginalADMAllRegularStationaryAtlas
end
end EMClassification.Tod3.ChartCovariance
