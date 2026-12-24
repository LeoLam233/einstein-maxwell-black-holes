import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_TOTALLY_GEODESIC_ORDINARY_HORIZON_GRAPH_SENDS_EVERY_GENUINE_SMALL_PHYSICAL_TANGENT_EXPONENTIAL_INTO_THE_ACTUAL_CLOSED_HORIZON_ON_ONE_OPEN_LAUNCH_ROOM_R3
import TOD6_OTHER_END_ACTUAL_C30R_ON_EVERY_ATTAINED_SIGNED_AFFINE_PARAMETER_THE_ORIGINAL_MAXIMAL_GEODESIC_IS_THE_CANONICAL_TRUE_SPACETIME_EXPONENTIAL_OF_THE_SCALED_INITIAL_VECTOR_EVEN_ON_THE_NEGATIVE_SIDE_R3
import TOD6_OTHER_END_ACTUAL_THE_SAME_ORIGINAL_SMOOTH_BOX_READS_THE_TRUE_GRAPH_AND_NULL_ORBIT_TANGENT_AT_EVERY_MOVING_NONCENTRAL_HORIZON_POINT_R2
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_VISIBLE_ORDINARY_HORIZON_POINT_CONSTRUCTS_ITS_OWN_GENUINE_NULL_GENERATOR_SCREEN_AND_TRANSVERSE_NORMALIZED_ON_THE_SAME_SMOOTH_PHYSICAL_HEIGHT_AND_STATIONARY_FIELD_R3
import TOD6_HORIZON_ACTUAL_GRAPH_TANGENT_DEFINING_KERNEL
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_AFFINE_GEODESIC_DOMAIN_FROM_EVERY_PHYSICAL_INITIAL_PHASE_CONTAINS_A_TRUE_POSITIVE_WIDTH_ABOUT_ZERO_BY_THE_ACTUAL_METRIC_IVP_R4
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

open ClassificationInput in
theorem ClassificationInput.every_genuine_velocity_of_a_true_horizon_arc_at_a_visible_ordinary_point_has_its_maximal_original_affine_geodesic_on_the_same_physical_null_sheet_for_all_sufficiently_small_signed_times
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(ordinary:p∈H.Hplus)(k:TVec p)
    (c:ℝ→M)(c0:c 0=p)(cc:ContinuousAt c 0)(stay:∀ᶠ t:ℝ in 𝓝 0,c t∈H.HplusClosed)
    (der:HasDerivAt (fun t:ℝ=>(extChartAt STModel p) (c t)) (chartForward p p k) 0):
    ∀ᶠ t:ℝ in 𝓝 0,t∈H.originalCenteredAffineDomain (p,k) ∧
      (H.originalCenteredAffinePhase (p,k) t).1∈H.HplusClosed:=by
  let : MeasurableSpace M:=borel M
  let : BorelSpace M:=⟨rfl⟩
  obtain ⟨V,_,_,D,rig,_⟩:=H.every_true_visible_ordinary_future_event_owns_a_native_null_screen_frame_normalized_on_the_exact_original_defining_height_and_stationary_field p ordinary.1 ordinary.2
  let e:=extChartAt STModel p
  let z:=e p
  let J:=fluxBoxFrame 1 (by norm_num)
  let X:=fun y:SpaceModel=>J (D.b y,y)
  have X0:X 0=0:=by change J (D.b 0,0)=0;rw [D.center];exact map_zero J
  have diff: DifferentiableAt ℝ D.b 0:=by
    obtain ⟨h,hh,bb,_⟩:=rig
    exact (bb.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hh))).differentiableAt (by simp)
  have gd: DifferentiableAt ℝ (horizonActualGraphDefining D.b) 0:=
    (D.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ rig).2.1.differentiableAt (by norm_num)
  let v:=D.L.symm (chartForward p p k)
  have nt:fderiv ℝ (horizonActualGraphDefining D.b) 0 v=0:=by
    have ker:=D.other_end_actual_velocity_of_a_true_ordinary_horizon_orbit_is_in_the_same_noncentral_graph_kernel p (mem_extChartAt_source p) k c c0 cc stay der
    simpa only [sub_self,map_zero] using ker (by simpa only [sub_self,map_zero] using mem_ball_self (x:=(0:SpaceTimeModel)) D.radius_pos) (by simpa only [sub_self,map_zero] using gd)
  have tx:fderiv ℝ (horizonActualGraphDefining D.b) (X 0) v=0:=X0.symm ▸ nt
  obtain ⟨a,va⟩:=(horizon_written_graph_tangent_iff_defining_kernel D.b diff v).2 tx
  obtain ⟨O,_,o0,openLaunch⟩:=D.the_original_totally_geodesic_horizon_sheet_takes_every_small_true_tangent_exponential_in_its_genuine_local_launch_room_into_the_actual_original_closed_horizon rig
  obtain ⟨W,Wo,w0,expOn⟩:=openLaunch 0 o0
  have launch:∀ᶠ t:ℝ in 𝓝 0,((0:SpaceModel),t • a)∈W:=by
    have con:Continuous (fun t:ℝ=>((0:SpaceModel),t • a)):=continuous_const.prodMk (continuous_id.smul continuous_const)
    apply (Wo.preimage con).mem_nhds;simpa only [mem_preimage,zero_smul] using w0
  obtain ⟨d,dp,radius⟩:=H.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis p k
  filter_upwards [launch,isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-d) d from ⟨neg_lt_zero.mpr dp,dp⟩)] with t accepted ht
  let r:=radius ht
  have eq:horizonActualAffinePhase z D.L (X 0,fderiv ℝ X 0 (t • a))=phaseIn p (p,t • k):=by
    apply Prod.ext
    · change z+D.L (X 0)=z;rw [X0,map_zero,add_zero]
    · change D.L (fderiv ℝ X 0 (t • a))=chartForward p p (t • k)
      rw [map_smul,show fderiv ℝ X 0 a=v from va,map_smul,map_smul,D.L.apply_symm_apply]
  have hh:=expOn ((0:SpaceModel),t • a) accepted
  change H.actualExpBase (phaseOut p (horizonActualAffinePhase z D.L (X 0,fderiv ℝ X 0 (t • a))))∈H.HplusClosed at hh
  rw [eq,phaseOut_in p (z:=(p,t • k)) (mem_extChartAt_source p)] at hh
  exact ⟨r,(H.the_actual_canonical_physical_exponential_at_any_attained_signed_scalar_multiple_of_the_original_initial_velocity_is_the_same_true_maximal_affine_phase_with_its_velocity_scaled_by_that_very_scalar (p,k) t r).2 ▸ hh⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_genuine_velocity_of_a_true_horizon_arc_at_a_visible_ordinary_point_has_its_maximal_original_affine_geodesic_on_the_same_physical_null_sheet_for_all_sufficiently_small_signed_times
