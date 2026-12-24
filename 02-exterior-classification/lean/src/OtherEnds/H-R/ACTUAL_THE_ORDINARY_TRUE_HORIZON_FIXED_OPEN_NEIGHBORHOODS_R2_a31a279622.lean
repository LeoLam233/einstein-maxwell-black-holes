import TOD6_OTHER_END_ACTUAL_THE_SAME_TRUE_SMOOTH_NATIVE_GENERATOR_FLOW_OF_ALL_ORDERS_IS_SMOOTH_AT_EVERY_POINT_OF_ONE_COMMON_OPEN_PARAMETER_NEIGHBORHOOD
import TOD6_OTHER_END_ACTUAL_ONE_COMMON_OPEN_NEIGHBORHOOD_OF_FULL_SMOOTHNESS_FOR_A_GENUINE_COORDINATE_MAP_PASSES_TO_ITS_SAME_ACTUAL_INVERSE_ON_A_COMMON_OPEN_TARGET_NEIGHBORHOOD_R2
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_VISIBLE_ORDINARY_HORIZON_POINT_CONSTRUCTS_ITS_OWN_GENUINE_NULL_GENERATOR_SCREEN_AND_TRANSVERSE_NORMALIZED_ON_THE_SAME_SMOOTH_PHYSICAL_HEIGHT_AND_STATIONARY_FIELD_R3
import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_SMOOTH_ORIGINAL_HORIZON_GRAPH_HAS_A_REAL_SMOOTH_EXTENSION_OF_ITS_OWN_NORMAL_GRADIENT_ON_ONE_OPEN_FOUR_DIMENSIONAL_NATIVE_BOX
import TOD6_OTHER_END_ACTUAL_THE_NATIVE_INVERSE_OF_THE_GENUINE_SMOOTH_NULL_GENERATOR_FLOW_AND_ALL_ITS_ANGULAR_SCREEN_LABELS_ARE_SMOOTH_OF_ALL_ORDERS
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_INVERSE_NULL_SCREEN_FRAME_READS_THE_RADIAL_COMPONENT_AND_BOTH_TRANSVERSE_COMPONENTS_AS_THE_THREE_ORIGINAL_METRIC_PAIRINGS_R3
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

theorem ClassificationInput.the_original_visible_ordinary_sheet_owns_a_native_chart_straightening_its_own_metric_gradient_and_reading_its_two_true_screen_labels_without_an_input_orbit_or_mark_at_full_original_smoothness_on_two_fixed_open_neighborhoods
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)
    (hp:p∈H.HplusClosed) (hvis:p∈chronoFuture H.g H.timeDirection H.saturatedEnd):
    ∃ V:Set M,IsOpen V ∧ p∈V ∧ ∃ D:H.ActualHorizonGraphBox p V,D.OriginalSmoothPhysicalHorizon ∧
      ∃ (k X Y:TVec p) (Φ:OriginalGeneratorTubeParameters→SpaceTimeModel) (R:SpaceTimeModel→OriginalGeneratorTubeParameters),
        let z:=extChartAt STModel p p
        let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
        let Z:=chartGradient G (horizonActualGraphDefining D.b)
        let m:=fun v:TVec p=>D.L.symm (chartForward p p v)
        k≠0 ∧ H.g p k k=0 ∧ LightScreen (H.g p) k X Y ∧ H.g p k (H.T p)=0 ∧ m k=Z 0 ∧
        Φ 0=0 ∧ R 0=0 ∧ ContDiffAt ℝ ∞ Φ 0 ∧ ContDiffAt ℝ ∞ R 0 ∧
        (∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,ContDiffAt ℝ ∞ Φ q) ∧ (∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ ∞ R y) ∧
        (∀ᶠ q in 𝓝 (0:OriginalGeneratorTubeParameters),R (Φ q)=q) ∧
        (∀ᶠ y in 𝓝 (0:SpaceTimeModel),Φ (R y)=y ∧ fderiv ℝ R y (Z y)=(1,(0,0))) ∧
        (∀ v:TVec p,(fderiv ℝ R 0 (m v)).2.2=H.g p k v ∧
          (fderiv ℝ R 0 (m v)).2.1=(H.g p X v,H.g p Y v)) ∧
        ∃ J:SpaceTimeModel≃L[ℝ]OriginalGeneratorTubeParameters,HasFDerivAt R J.toContinuousLinearMap 0 ∧
          ∀v:SpaceTimeModel,fderiv ℝ (horizonActualGraphDefining D.b) 0 v=(J v).2.2:=by
  obtain ⟨V,op,pV,D,rig,_,k,X,Y,N,ne,nn,sc,kn,xn,yn,_,st,norm,law⟩:=
    H.every_true_visible_ordinary_future_event_owns_a_native_null_screen_frame_normalized_on_the_exact_original_defining_height_and_stationary_field p hp hvis
  let e:=extChartAt STModel p
  let z:=e p
  let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
  let f:=horizonActualGraphDefining D.b
  let m:=fun v:TVec p=>D.L.symm (chartForward p p v)
  let B:=chartB G 0
  have room:p∈e.source:=mem_extChartAt_source p
  have read(u v:TVec p):B (m u) (m v)=H.g p u v:=by
    dsimp only [B,G,m]
    rw [nullFluxBoxMetric_bilinear,map_zero,add_zero,D.L.apply_symm_apply,D.L.apply_symm_apply]
    rw [chartB_read_at_source _ p p room,chartBackward_forward p p room u,chartBackward_forward p p room v]
  have hz:=D.written_box 0 (mem_closedBall_self D.radius_pos.le)
  have sym:=((H.actual_horizon_affine_connection_and_jet p z D.L hz).1).symm
  have L:LightScreen B (m k) (m X) (m Y):=⟨(read k X).trans sc.kX,(read k Y).trans sc.kY,(read X X).trans sc.XX,(read Y Y).trans sc.YY,(read X Y).trans sc.XY⟩
  obtain ⟨J,cols⟩:=L.actual_original_tube_parameter_columns_equiv sym ((read k k).trans nn)
    ((read k N).trans kn) ((read X N).trans xn) ((read Y N).trans yn)
  obtain ⟨a,K,ha,smooth,_,eq⟩:=D.the_exact_true_null_gradient_field_owns_an_original_smooth_four_dimensional_extension_equal_on_a_whole_native_box rig
  have k0:K 0=chartGradient G f 0:=eq (mem_closedBall_self ha.le)
  have col:J (1,(0,0))=K 0:=by
    rw [cols,k0,←norm]
    simp only [Prod.fst_zero,Prod.snd_zero,zero_smul,one_smul,add_zero]
    rfl
  obtain ⟨Φ,zero,reg,regN,jet,clock,_⟩:=the_actual_original_smooth_generator_flow_through_a_native_three_column_slice_has_its_true_germs_and_the_prescribed_four_column_jacobian_at_full_original_smoothness_on_one_common_open_parameter_room K smooth J col
  obtain ⟨R,r0,co,dr,inv,trace⟩:=the_actual_native_null_generator_flow_translates_only_its_own_time_coordinate_on_a_whole_open_neighborhood_and_owns_its_exact_label_readback_at_full_original_smoothness K Φ J zero reg jet clock
  have hRows:=L.the_three_inverse_true_null_screen_columns_are_the_original_null_and_spacelike_metric_covectors sym
    ((read k k).trans nn) ((read k N).trans kn) ((read X N).trans xn) ((read Y N).trans yn) J cols
  have fAll:∀ᶠ v in 𝓝 (R 0),ContDiffAt ℝ ∞ Φ v:=by rw [r0];exact regN
  have back:R ∘ Φ=ᶠ[𝓝 (R 0)] id:=by rw [r0];exact inv
  have coAll:=a_fixed_open_room_of_all_orders_regularity_of_the_real_forward_chart_passes_to_its_same_inverse_on_one_fixed_open_target_room_without_intersecting_infinitely_many_order_dependent_neighborhoods Φ R 0 fAll (co.of_le (by simp)) back (trace.mono fun _ h=>h.1)
  refine ⟨V,op,pV,D,rig,k,X,Y,Φ,R,ne,nn,sc,st,norm,zero,r0,reg,co,regN,coAll,inv,?_,?_,?_⟩
  · filter_upwards [trace,closedBall_mem_nhds (0:SpaceTimeModel) ha] with y hy hyb
    exact ⟨hy.1,by rw [←eq hyb];exact hy.2⟩
  · intro v
    rw [dr.fderiv]
    obtain ⟨b,π⟩:=hRows (m v)
    exact ⟨b.trans (read k v),π.trans (Prod.ext (read X v) (read Y v))⟩
  · refine ⟨J.symm,dr,?_⟩
    intro v
    let w:TVec p:=chartBackward p p (D.L v)
    have mw:m w=v:=by
      change D.L.symm (chartForward p p (chartBackward p p (D.L v)))=v
      rw [chartForward_backward p p room,D.L.symm_apply_apply]
    have invRad:((J.symm) v).2.2=B (m k) v:=(hRows v).1
    calc
      fderiv ℝ f 0 v=fderiv ℝ f 0 (m w):=congrArg _ mw.symm
      _=H.g p k w:=(law w).symm
      _=B (m k) (m w):=(read k w).symm
      _=B (m k) v:=congrArg _ mw
      _=((J.symm) v).2.2:=invRad.symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_visible_ordinary_sheet_owns_a_native_chart_straightening_its_own_metric_gradient_and_reading_its_two_true_screen_labels_without_an_input_orbit_or_mark_at_full_original_smoothness_on_two_fixed_open_neighborhoods
