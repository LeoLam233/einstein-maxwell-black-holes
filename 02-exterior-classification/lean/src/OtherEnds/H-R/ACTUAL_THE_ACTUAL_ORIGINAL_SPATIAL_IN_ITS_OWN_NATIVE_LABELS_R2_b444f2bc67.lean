import TOD6_OTHER_END_ACTUAL_THE_TRUE_PULLBACK_OF_THE_ORIGINAL_SPACETIME_METRIC_TO_ANY_SINGLE_ACTUAL_SMOOTH_SECTION_HAS_ALL_ITS_PHYSICAL_BILINEAR_COEFFICIENTS_SMOOTH_ON_A_COMMON_NATIVE_OPEN_NEIGHBORHOOD_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_BOTH_CONTINUATIONS_SMOOTH_GERM
import TOD6_OTHER_END_ACTUAL_EVERY_SELECTED_ORIGINAL_CORNER_LABEL_RETURNS_ITS_OWN_ACTUAL_ANGULAR_KILLING_FIELD_WHOSE_LIP_PUSHFORWARD_IS_THE_ORIGINAL_STATIONARY_GENERATOR_THROUGHOUT_THE_COMMON_DOUBLE_SHEET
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

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M}
def actualAngularLipImmersion (D:H.OriginalOneSideCornerJetBox p) (y:OriginalCornerTransversePlane D.axis):M:=
  (extChartAt STModel p).symm (extChartAt STModel p p+D.frame (D.timeActualLip y,D.spatialActualLip y))
def actualAngularLipMetric (D:H.OriginalOneSideCornerJetBox p) (y u v:OriginalCornerTransversePlane D.axis):ℝ:=
  let L:=mfderiv 𝓘(ℝ,OriginalCornerTransversePlane D.axis) STModel D.actualAngularLipImmersion y
  H.g (D.actualAngularLipImmersion y) (L u) (L v)

omit [MeasurableSpace M] [BorelSpace M] in
theorem the_physical_native_lip_map_and_its_own_actual_metric_are_jointly_smooth_in_one_original_label_germ (D:H.OriginalOneSideCornerJetBox p):
    (∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),
      ContMDiffAt 𝓘(ℝ,OriginalCornerTransversePlane D.axis) STModel ∞ D.actualAngularLipImmersion y) ∧
    ∀ᶠ y in 𝓝 (0:OriginalCornerTransversePlane D.axis),∀u v:OriginalCornerTransversePlane D.axis,
      ContDiffAt ℝ ∞ (fun t=>D.actualAngularLipMetric t u v) y:=by
  let V:=OriginalCornerTransversePlane D.axis
  let I:=𝓘(ℝ,V)
  let e:=extChartAt STModel p
  let J:=fun y:V=>e p+D.frame (D.timeActualLip y,D.spatialActualLip y)
  have reg:∀ᶠ y in 𝓝 (0:V),ContMDiffAt I STModel ∞ D.actualAngularLipImmersion y:=by
    filter_upwards [D.same_box_lip_actual_spatial_time_and_side_near_center,D.other_end_actual_native_near_lip_chart_exact.2] with y s chart
    have j:ContDiffAt ℝ ∞ J y:=contDiffAt_const.add (D.frame.contDiff.contDiffAt.comp y (s.2.1.prodMk s.1))
    have es:ContMDiffAt STModel STModel ∞ e.symm (J y):=(contMDiffOn_extChartAt_symm (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds chart.1)
    exact es.comp y (contMDiffAt_iff_contDiffAt.mpr j)
  exact ⟨reg,H.the_true_bilinear_pullback_of_the_original_metric_to_a_genuine_common_open_smooth_section_is_smooth_to_every_order_on_one_actual_neighborhood_simultaneously_for_all_native_vector_slots D.actualAngularLipImmersion 0 reg⟩
end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_physical_native_lip_map_and_its_own_actual_metric_are_jointly_smooth_in_one_original_label_germ
