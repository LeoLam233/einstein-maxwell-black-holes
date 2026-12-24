import TOD6_OTHER_END_ACTUAL_ANY_ACTUAL_SMOOTH_ANGULAR_FIELD_ON_ONE_TRUE_SELECTED_CORNER_ROOM_OWNS_A_JOINT_LOCAL_FLOW_ON_A_SINGLE_OPEN_BOX_REMAINING_IN_THE_SAME_GEOMETRIC_GERM_R2
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_STATIONARY_MOTION_STARTING_AT_NEARBY_POINTS_OF_A_SELECTED_CORNER_OR_ORDINARY_CHART_SOLVES_THE_SAME_ORIGINAL_KILLING_ODE_IN_ONE_PHYSICAL_CHART_FOR_A_COMMON_TIME_BOX_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_UNIQUE_LOCAL_EXTENSIONS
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

theorem ClassificationInput.the_native_flow_of_a_genuine_angular_Killing_field_maps_to_the_original_spacetime_stationary_orbit_not_merely_to_a_curve_with_the_same_initial_velocity
    {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)(z:E)(J:E→SpaceTimeModel)(Y:E→E)
    (geo:∀ᶠ u in 𝓝 z,ContDiffAt ℝ ∞ Y u ∧ ContDiffAt ℝ ∞ J u ∧ J u∈(extChartAt STModel p).target ∧
      fderiv ℝ J u (Y u)=Tod4.writtenGenerator H.flow p (J u)):
    let e:=extChartAt STModel p
    ∃d>0,∃P:E×ℝ→E,∀x∈ball z d,P (x,0)=x ∧ ∀t∈Ioo (-d) d,
      ContDiffAt ℝ ∞ P (x,t) ∧ HasDerivAt (fun s:ℝ=>P (x,s)) (Y (P (x,t))) t ∧
      e.symm (J (P (x,t)))=H.flow.eval t (e.symm (J x)):=by
  let e:=extChartAt STModel p
  let K:=Tod4.writtenGenerator H.flow p
  obtain ⟨a,ha,box⟩:=H.one_fixed_true_spacetime_chart_carries_the_original_stationary_Killing_ode_simultaneously_for_all_nearby_initial_points_and_a_common_two_sided_time_interval p (J z) geo.self_of_nhds.2.2.1
  let A:Set E:={u|ContDiffAt ℝ ∞ J u ∧ J u∈e.target ∧ fderiv ℝ J u (Y u)=K (J u) ∧ J u∈ball (J z) a}
  have inA:∀ᶠ u in 𝓝 z,ContDiffAt ℝ ∞ Y u ∧ u∈A:=by
    filter_upwards [geo,geo.self_of_nhds.2.1.continuousAt.eventually (ball_mem_nhds (J z) ha)] with u h q
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,q⟩
  obtain ⟨δ,hδ,P,nat⟩:=a_smooth_two_dimensional_native_corner_field_and_its_actual_geometry_own_a_uniform_joint_flow_staying_in_the_same_germ_for_all_initial_labels_and_both_small_times Y z A inA
  let d:=min a δ
  have pos:0<d:=lt_min ha hδ
  have da:d≤a:=min_le_left _ _
  have dδ:d≤δ:=min_le_right _ _
  have sub{r:ℝ}(h:d≤r):Ioo (-d) d⊆Ioo (-r) r:=fun _ t=>⟨(neg_le_neg h).trans_lt t.1,t.2.trans_le h⟩
  have zero:(0:ℝ)∈Ioo (-d) d:=⟨neg_lt_zero.mpr pos,pos⟩
  refine ⟨d,pos,P,?_⟩
  intro x hx
  obtain ⟨init,ode⟩:=nat x ((ball_subset_ball dδ) hx)
  have center:x∈A:=init ▸ (ode 0 (sub dδ zero)).1
  let f:=fun t:ℝ=>J (P (x,t))
  let g:=fun t:ℝ=>e (H.flow.eval t (e.symm (J x)))
  let I:=Ioo (-d) d
  have q0:J x∈ball (J z) a:=center.2.2.2
  have fd(t:ℝ)(ht:t∈I):HasDerivAt f (K (f t)) t:=by
    obtain ⟨loc,_,der⟩:=ode t (sub dδ ht)
    have jh:HasFDerivAt J (fderiv ℝ J (P (x,t))) ((fun r:ℝ=>P (x,r)) t):= (loc.1.differentiableAt (by simp)).hasFDerivAt
    have right:HasDerivAt (J ∘ fun r:ℝ=>P (x,r)) (fderiv ℝ J (P (x,t)) (Y (P (x,t)))) t:=jh.comp_hasDerivAt t der
    rw [loc.2.2.1] at right
    exact right
  have gd(t:ℝ)(ht:t∈I):HasDerivAt g (K (g t)) t:=(box (J x) q0).2 t (sub da ht) |>.2
  have fs:MapsTo f I e.target:=fun t ht=>(ode t (sub dδ ht)).1.2.1
  have gs:MapsTo g I e.target:=fun t ht=>e.map_source ((box (J x) q0).2 t (sub da ht)).1
  have reg(q:SpaceTimeModel)(hq:q∈e.target):∃U∈𝓝 q,∃W:SpaceTimeModel→SpaceTimeModel,ContDiffAt ℝ 1 W q ∧ EqOn W K (e.target∩U):=
    ⟨univ,univ_mem,K,(H.the_original_physical_Killing_vector_written_in_one_genuine_chart_is_smooth_of_all_orders_on_the_whole_chart_target p q hq).of_le (by simp),fun _ _=>rfl⟩
  have same:f 0=g 0:=by change J (P (x,0))=e (H.flow.eval 0 (e.symm (J x)));rw [init,H.flow.zero,e.right_inv center.2.1]
  have uniq:=horizon_actual_slice_ode_unique_with_local_extensions K e.target (I:=I) isOpen_Ioo isPreconnected_Ioo f g fd gd fs gs reg zero same
  refine ⟨init,?_⟩
  intro t ht
  refine ⟨(ode t (sub dδ ht)).2.1,(ode t (sub dδ ht)).2.2,?_⟩
  have eq:e.symm (J (P (x,t)))=e.symm (e (H.flow.eval t (e.symm (J x)))):=congrArg e.symm (uniq ht)
  exact eq.trans (e.left_inv ((box (J x) q0).2 t (sub da ht)).1)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_native_flow_of_a_genuine_angular_Killing_field_maps_to_the_original_spacetime_stationary_orbit_not_merely_to_a_curve_with_the_same_initial_velocity
