import TOD6_OTHER_END_ACTUAL_C30R_THE_BARE_ORIGINAL_ORDINARY_GENERATOR_ROOM_OWNS_ONE_ACTUAL_SMOOTH_WRITTEN_FOUR_DIMENSIONAL_CHART_WITH_FULL_RANK_AT_EVERY_NEARBY_POINT_AND_THE_SAME_PHYSICAL_ZERO_FACE_R5
import TOD6_OTHER_END_ACTUAL_C30R_THE_SCALAR_NONAFFINITY_OF_THE_TRUE_NATIVE_GENERATOR_IS_SMOOTH_IN_ALL_THREE_HORIZON_VARIABLES_FROM_ITS_OWN_SMOOTH_SPACETIME_ROOM_AND_PHYSICAL_METRIC_R8
import TOD2_REALIZATION_ACTUAL_WRITTEN_PHYSICAL_PULL_BY_NATIVE_COLUMNS_R2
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

theorem OriginalNormalizedSmoothNullLeafRoom.the_original_ordinary_physical_room_produces_the_actual_smooth_nonaffinity_of_its_own_clock_at_every_point_of_one_fixed_open_neighborhood
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalNormalizedSmoothNullLeafRoom H p) (ord:p∈H.Hplus):
    let F:=A.trueAffineExtendedRoom; let j:=fun y:OriginalOneSheetWidePlane=>F (y,0)
    let W:OriginalOneSheetWidePlane:=(1,0);let G:=coordTensor H.g p
    ∃κ:OriginalOneSheetWidePlane→ℝ,∀ᶠ y in 𝓝 0,ContDiffAt ℝ ∞ κ y ∧
      immersionA G j y W=κ y • fderiv ℝ j y W ∧ ContDiffAt ℝ ∞ j y ∧ j y∈(extChartAt STModel p).target:=by
  intro F j W G
  let R:=A.actualTimeAngleSweep
  let e:=extChartAt STModel p
  let I:=𝓘(ℝ,OriginalOneSheetWidePlane)
  let n:=fun y:OriginalOneSheetWidePlane=>fderiv ℝ F (y,0) ((0:OriginalOneSheetWidePlane),1)
  let K:=fun y:OriginalOneSheetWidePlane=>fderiv ℝ j y W
  let B:=fun y:OriginalOneSheetWidePlane=>chartB G (j y)
  let κ:=fun y:OriginalOneSheetWidePlane=>B y (n y) (immersionA G j y W)/B y (n y) (K y)
  let L:OriginalOneSheetWidePlane→L[ℝ]OriginalOneSheetWidePlane×ℝ:=(ContinuousLinearMap.id ℝ _).prod 0
  have lin:Tendsto L (𝓝 0) (𝓝 0):=L.map_zero ▸ L.continuous.continuousAt.tendsto
  have shape:=lin.eventually A.the_true_ordinary_generator_flow_box_after_inserting_its_original_physical_spacetime_chart_has_bijective_differential_and_all_orders_regularities_throughout_one_genuine_neighborhood
  have phys:=A.the_sweep_of_this_specific_normalized_ordinary_room_reads_its_same_physical_angular_metric_at_every_nearby_clock_and_annihilates_arbitrary_clock_components_in_both_slots ord
  have rad:∀ᶠ y in 𝓝 (0:OriginalOneSheetWidePlane),∀u,immersionMetric G j y u W=0:=by
    filter_upwards [shape,phys] with y trueChart source
    have h:R y∈e.source:=trueChart.2.1
    have differential(z:OriginalOneSheetWidePlane):fderiv ℝ j y z=chartForward p (R y) (mfderiv I STModel R y z):=by
      change fderiv ℝ (e ∘ R) y z=_
      have se:MDifferentiableAt STModel STModel e (R y):=
        (contMDiffAt_extChartAt' (n:=∞) (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using h)).mdifferentiableAt (by simp)
      rw [←mfderiv_eq_fderiv,mfderiv_comp y se (source.1.mdifferentiableAt (by simp))];rfl
    intro u
    change chartB (coordTensor H.g p) (e (R y)) (fderiv ℝ j y u) (fderiv ℝ j y W)=0
    rw [ConverseGlue.actual_coordTensor_bilinear_uses_exact_backward_tangents H.g p (R y) h,differential u,differential W,chartBackward_forward p _ h,chartBackward_forward p _ h]
    rw [source.2 u W]
    let D₀:=mfderiv 𝓘(ℝ,ℝ×(ℝ×ℝ)) STModel A.actualTimeAngleSweep ((0:ℝ),y.2)
    let U₀:=H.g (A.actualTimeAngleSweep ((0:ℝ),y.2)) (D₀ ((0:ℝ),u.2))
    exact (congrArg (fun w:SpaceTimeModel=>U₀ w) D₀.map_zero).trans U₀.map_zero
  have wn:W≠0:=by intro e';have z:(1:ℝ)=0:=congrArg Prod.fst e';exact one_ne_zero z
  refine ⟨κ,?_⟩
  filter_upwards [shape,eventually_eventually_nhds.mpr rad] with y chart row
  obtain ⟨fit,_,cs,inv⟩:=chart
  obtain ⟨nz,eq⟩:=H.the_genuine_physical_metric_in_a_true_four_dimensional_null_room_supplies_its_native_clock_nonaffinity_by_the_room_own_transverse_column
    p F y W wn (cs.of_le (by simp)) inv fit row
  exact ⟨H.the_scalar_returned_by_the_true_physical_transverse_column_of_a_native_horizon_chart_is_itself_jointly_smooth_in_its_clock_and_two_labels p F y W cs fit nz,eq,cs.comp y L.contDiff.contDiffAt,fit⟩
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_original_ordinary_physical_room_produces_the_actual_smooth_nonaffinity_of_its_own_clock_at_every_point_of_one_fixed_open_neighborhood
