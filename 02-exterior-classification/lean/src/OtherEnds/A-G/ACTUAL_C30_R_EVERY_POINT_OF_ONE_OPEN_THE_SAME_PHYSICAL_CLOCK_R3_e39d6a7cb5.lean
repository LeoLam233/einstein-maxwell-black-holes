import TOD6_OTHER_END_ACTUAL_C30R_ANY_NONZERO_TRUE_NULL_VELOCITY_OF_AN_ORDINARY_ORIGINAL_HORIZON_ARC_AT_AN_ARBITRARY_NATIVE_TIME_IS_AN_ORIENTED_OR_REVERSE_ORIENTED_PHYSICAL_MARK_OF_THAT_EXACT_EVENT_R4
import TOD6_OTHER_END_ACTUAL_C30R_THE_VELOCITY_IN_THE_JOINT_AFFINE_CHART_AND_THE_REAL_FIXED_ANGLE_CURVE_OF_THE_SELECTED_ORDINARY_SHEET_ARE_THE_SAME_ORIGINAL_MAXIMAL_PHASE_ON_A_FULL_NEIGHBORHOOD_R4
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

theorem OriginalNormalizedSmoothNullLeafRoom.at_every_point_of_the_same_true_ordinary_open_native_sheet_its_actual_clock_velocity_supplies_the_oriented_horizon_mark_in_one_of_the_two_physical_directions
    {H:ClassificationInput (M:=M) (S:=S)} {p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p):
    ∀ᶠ v:OriginalOneSheetWidePlane in 𝓝 0,let b:=A.actualTimeAngleSweep v
      let k:=velocity (fun t:ℝ=>A.actualTimeAngleSweep (t,v.2)) v.1
      H.trueOrientedOrdinaryHorizonVelocity b k ∨ H.trueOrientedOrdinaryHorizonVelocity b (-k):=by
  let L:=fun v:OriginalOneSheetWidePlane=>(v.1,(v.2,(0:ℝ)))
  have ls:ContDiff ℝ ∞ L:=contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hL:Tendsto L (𝓝 0) (𝓝 0):=ls.continuous.continuousAt.tendsto
  have h:=hL.eventually A.native_face
  filter_upwards [h,eventually_eventually_nhds.mpr h] with v data near
  let c:=fun t:ℝ=>A.actualTimeAngleSweep (t,v.2)
  have stay:∀ᶠ t in 𝓝 v.1,c t∈H.HplusClosed:=by
    have t:Tendsto (fun t:ℝ=>(t,v.2)) (𝓝 v.1) (𝓝 v):=(continuous_id.prodMk continuous_const).tendsto v.1
    exact (t.eventually near).mono (fun _ ok=>ok.2.1.mpr rfl)
  obtain ⟨m,d,e⟩:=data.2.2 rfl
  exact H.the_node_at_any_native_time_of_a_nonzero_genuine_null_curve_lying_locally_in_the_original_horizon_has_the_actual_oriented_generator_mark_in_one_of_its_two_clock_directions c v.1 m stay d e
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.at_every_point_of_the_same_true_ordinary_open_native_sheet_its_actual_clock_velocity_supplies_the_oriented_horizon_mark_in_one_of_the_two_physical_directions
