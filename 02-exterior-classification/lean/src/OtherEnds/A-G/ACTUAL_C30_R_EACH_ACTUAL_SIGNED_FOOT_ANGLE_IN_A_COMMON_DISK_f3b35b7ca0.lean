import TOD6_OTHER_END_ACTUAL_C30R_EVERY_NEARBY_ANGLE_IN_A_REGISTERED_SEPARATED_CORNER_FOOT_CHART_HAS_ITS_ACTUAL_NONZERO_NATIVE_OUTGOING_VELOCITY_AND_THE_WHOLE_RIGHT_GERM_OF_ITS_TRUE_NULL_FACE_IN_THE_SAME_SELECTED_SIDE_R2
import TOD6_OTHER_END_ACTUAL_C30R_ANY_TRUE_OUTGOING_PHYSICALLY_NULL_PART_OF_THE_CLOSED_SELECTED_HORIZON_FROM_A_BIFURCATION_LABEL_HAS_THE_REGISTERED_ANGULAR_ORIGIN_AND_POSITIVE_NATIVE_TANGENT_IF_IMMERSED
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_SIGNED_CORNER_FOOT_FLOW_PAYS_POSITIVELY_ORIENTED_MAXIMAL_AFFINE_INCIDENCE_OF_EVERY_REAL_CLOCK_SAMPLE_WITH_ITS_OWN_PHYSICAL_LIP_POINT_AND_OWN_MFDERIV_IN_THE_ORIGINAL_SPACETIME
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_BIFURCATION_ORIGIN_RELATION_ON_THE_SIGNED_PHYSICAL_CUT_PHASES_IS_SINGLE_VALUED_IN_THE_SEPARATED_SPACE_AND_TRANSPORTS_UNDER_EVERY_REAL_KILLING_TIME_AND_ANY_SAME_RAY_REREADING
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
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
theorem each_nearby_true_original_generator_of_the_corner_has_the_actual_separated_lip_label_as_its_origin_in_the_physical_incidence_relation_independently_of_the_receiving_chart
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}{D:H.OriginalOneSideCornerJetBox p}{b:Bool}{V:Set M}(A:D.ActualPhysicalFootChart b V):
    let X:=OriginalCornerTransversePlane D.axis;let E:=X×ℝ;let I:=𝓘(ℝ,E);let W:E:=(0,1)
    let J:=D.actualAngularLipImmersion;let Z:=OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let K:=fun u:E=>(A.flow u,mfderiv I STModel A.flow u W)
    ∃d>0,∀y:X,‖y‖<d→∀m:Z,m.point=J y→m.germ=𝓝[V] (J y)→m.point∈H.HplusClosed∩H.HminusClosed→
      ∀t∈Ico 0 d,H.OriginalSignedCutRayOrigin b (K (y,t)) m:=by
  intro X E I W J Z K
  have germs:=A.every_true_off_center_angular_origin_of_a_registered_corner_has_an_immersed_outgoing_arc_in_the_same_selected_original_closed_face_with_null_physical_velocity
  obtain ⟨r,rp,localData⟩:=Metric.mem_nhds_iff.mp germs
  obtain ⟨s,sp,physical⟩:=A.every_nearby_angular_label_and_every_original_outgoing_foot_sample_share_one_true_oriented_maximal_physical_ray_registered_by_their_actual_spacetime_points_and_differentials
  let d:=min r s
  refine ⟨d,lt_min rp sp,?_⟩
  intro y hy m project reg both t ht
  have yr:y∈ball (0:X) r:=mem_ball_zero_iff.mpr (hy.trans_le (min_le_left ..))
  obtain ⟨f0,col,non,data⟩:=localData yr
  let f:=fun v:ℝ=>A.flow (y,v)
  have base:f 0=m.point:=f0.trans project.symm
  obtain ⟨B⟩:=H.both_genuine_normalized_axes_at_each_actual_separated_double_corner_own_their_original_positive_interior_side_and_canonical_physical_columns m both.1 both.2
  have eq:m.germ=𝓝[V] m.point:=by rw [project];exact reg
  have close:=(two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point m V B.side eq B.germ).2
  have toM:Tendsto f (𝓝 0) (𝓝 m.point):=by
    have c:ContinuousAt f 0:=data.self_of_nhds.1.continuousAt
    simpa only [base] using c.tendsto
  have hit:∀ᶠ v:ℝ in 𝓝 0,0<v→f v∈closure B.side∩(if b then H.HplusClosed else H.HminusClosed) ∧ H.g (f v) (velocity f v) (velocity f v)=0:=by
    filter_upwards [data,toM.eventually close] with v dv same
    exact fun pos=>⟨⟨same.mp (dv.2 pos).1.1,(dv.2 pos).1.2⟩,(dv.2 pos).2⟩
  obtain ⟨_,_,positive,mult⟩:=(B.foot b).any_smooth_immersed_outgoing_null_arc_in_the_selected_closed_horizon_has_the_actual_angular_origin_and_is_a_positive_multiple_of_the_registered_native_clock_at_the_lip f base (data.mono (fun _ a=>a.1)) non hit
  let a:=deriv (fun v:ℝ=>((B.foot b).read (f v)).2) 0
  have scale:K (y,0)=phaseScale a (B.phase b):=Prod.ext base (col.symm.trans mult)
  have src:=H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator.1 _ _ a positive scale
  obtain ⟨Φ,_,_,atTime⟩:=physical y (hy.trans_le (min_le_right ..))
  obtain ⟨dom,c,cp,matchR⟩:=atTime t ⟨ht.1,ht.2.trans_le (min_le_right ..)⟩
  have edge:H.originalSameOrientedAffineGenerator (K (y,0)) (K (y,t)):=⟨_,dom,c,cp,matchR⟩
  have equiv:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
  exact ⟨both,B,equiv.trans (equiv.symm src) edge⟩
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.each_nearby_true_original_generator_of_the_corner_has_the_actual_separated_lip_label_as_its_origin_in_the_physical_incidence_relation_independently_of_the_receiving_chart
