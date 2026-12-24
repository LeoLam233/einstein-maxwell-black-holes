import TOD6_OTHER_END_ACTUAL_C30R_EVERY_POINT_OF_ONE_OPEN_TRUE_ORDINARY_NATIVE_NULL_SHEET_HAS_AN_ACTUAL_ORIENTED_OR_REVERSED_GENERATOR_GERM_OF_THE_SAME_PHYSICAL_CLOCK_R3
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

open ClassificationInput
theorem OriginalNormalizedSmoothNullLeafRoom.an_actual_compact_ordinary_edge_graph_supplies_its_smooth_written_physical_null_column_and_its_time_orientation_without_presupposing_smoothness_of_a_global_initial_mark
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus)
    (C:Set M)(q:(ℝ×ℝ)→C)(h:(ℝ×ℝ)→ℝ)(hz:h 0=0)(hs:ContDiffAt ℝ ∞ h 0)
    (rep:∀ᶠ y in 𝓝 (0:ℝ×ℝ),(q y).val=A.actualTimeAngleSweep (h y,y)):
    (q 0).val∈(extChartAt STModel p).source ∧
    ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (fun y=>(q y).val) 0 ∧
    ∃l:(y:ℝ×ℝ)→TVec (q y).val,ContDiffAt ℝ ∞ (fun y=>chartForward p (q y).val (l y)) 0 ∧
      ∀ᶠ y in 𝓝 (0:ℝ×ℝ),H.trueOrientedOrdinaryHorizonVelocity (q y).val (l y) ∨ H.trueOrientedOrdinaryHorizonVelocity (q y).val (-(l y)):=by
  let Y:=ℝ×ℝ;let D:=OriginalOneSheetWidePlane;let J:=A.actualTimeAngleSweep;let e:=extChartAt STModel p
  let G:=fun y:Y=>(h y,y);let F:=A.trueAffineExtendedRoom;let z:=fun v:D=>(v,(0:ℝ));let j:=F∘z
  have gs:ContDiffAt ℝ ∞ G 0:=hs.prodMk contDiffAt_id
  have g0:G 0=0:=Prod.ext hz rfl
  have gt:Tendsto G (𝓝 0) (𝓝 0):=g0 ▸ gs.continuousAt.tendsto
  have zs:ContDiff ℝ ∞ z:=contDiff_id.prodMk contDiff_const
  have zt:Tendsto z (𝓝 0) (𝓝 0):=zs.continuous.continuousAt.tendsto
  have sh:=zt.eventually A.the_true_ordinary_generator_flow_box_after_inserting_its_original_physical_spacetime_chart_has_bijective_differential_and_all_orders_regularities_throughout_one_genuine_neighborhood
  have js:ContDiffAt ℝ ∞ j 0:=sh.self_of_nhds.2.2.1.comp 0 zs.contDiffAt
  have rss:=A.the_sweep_of_this_specific_normalized_ordinary_room_reads_its_same_physical_angular_metric_at_every_nearby_clock_and_annihilates_arbitrary_clock_components_in_both_slots ord
  have sm:ContMDiffAt 𝓘(ℝ,Y) STModel ∞ (fun y=>(q y).val) 0:=by
    apply (show ContMDiffAt 𝓘(ℝ,Y) STModel ∞ (J∘G) 0 from
      (show ContMDiffAt 𝓘(ℝ,D) STModel ∞ J (G 0) from g0.symm ▸ rss.self_of_nhds.1).comp 0 (contMDiffAt_iff_contDiffAt.mpr gs)).congr_of_eventuallyEq
    exact rep
  have ac:∀ᶠ y in 𝓝 (0:Y),(q y).val∈e.source:=by
    filter_upwards [rep,gt.eventually sh] with y eq f
    rw [eq];exact f.2.1
  let N:=fun y:Y=>fderiv ℝ j (G y) (1,0)
  have ns:ContDiffAt ℝ ∞ N 0:=by
    have d:ContDiffAt ℝ ∞ (fderiv ℝ j) (G 0):=g0.symm ▸ js.fderiv_right (by simp)
    exact (d.comp 0 gs).clm_apply contDiffAt_const
  let l:=fun y:Y=>chartBackward p (q y).val (N y)
  refine ⟨ac.self_of_nhds,sm,l,?_,?_⟩
  · exact ns.congr_of_eventuallyEq (ac.mono (fun _ a=>chartForward_backward p _ a _))
  · have got:=A.the_mark_formed_from_the_written_affine_ode_and_the_mark_formed_from_the_velocity_of_the_genuine_fixed_label_physical_curve_are_exactly_the_same_on_one_open_ordinary_room ord
    have arc:=A.at_every_point_of_the_same_true_ordinary_open_native_sheet_its_actual_clock_velocity_supplies_the_oriented_horizon_mark_in_one_of_the_two_physical_directions
    filter_upwards [rep,gt.eventually sh,gt.eventually got,gt.eventually arc] with y eqn row hit mark
    let b:=J (G y);let v:=velocity (fun t:ℝ=>J (t,y)) (h y)
    have jtarget:j (G y)∈e.target:=row.1
    have inp:phaseIn p (b,v)=(j (G y),N y):=by
      have hh:phaseOut p (j (G y),N y)=(b,v):=hit
      exact (congrArg (phaseIn p) hh.symm).trans (phaseIn_out p jtarget)
    have hh:chartForward p b v=N y:=congrArg Prod.snd inp
    have hback:chartBackward p b (N y)=v:=hh ▸ chartBackward_forward p b row.2.1 v
    change H.trueOrientedOrdinaryHorizonVelocity (q y).val (chartBackward p (q y).val (N y)) ∨ H.trueOrientedOrdinaryHorizonVelocity (q y).val (-(chartBackward p (q y).val (N y)))
    rw [show (q y).val=b from eqn,hback]
    exact mark
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.an_actual_compact_ordinary_edge_graph_supplies_its_smooth_written_physical_null_column_and_its_time_orientation_without_presupposing_smoothness_of_a_global_initial_mark
