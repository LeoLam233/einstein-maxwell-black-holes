import TOD6_OTHER_END_ACTUAL_STRICT_SPACELIKENESS_AT_THE_TRUE_ANGULAR_CENTRE_IS_OPEN_SIMULTANEOUSLY_IN_EVERY_SCREEN_DIRECTION_R5
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_SPACELIKE_R5
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_ORIGINAL_SPATIAL_CORNER_SURFACE_HAS_A_SINGLE_INTRINSIC_SMOOTH_PHYSICAL_METRIC_ON_THE_REAL_TWO_DIMENSIONAL_LIP_IN_ITS_OWN_NATIVE_LABELS_R2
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_same_native_screen_metric_read_from_the_genuine_corner_immersion_is_positive_definite_in_all_directions_on_one_full_open_ball_of_original_angles
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p):
    let V:=OriginalCornerTransversePlane D.axis
    ∃r>0,∀y∈ball (0:V) r,∀w:V,w≠0→0<D.actualAngularLipMetric y w w:=by
  intro V
  let e:=extChartAt STModel p
  let z:=e p
  let J:=fun y:V=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
  let F:=D.actualAngularLipImmersion
  let I:=𝓘(ℝ,V)
  let G:=fun y:V=>(chartB (coordTensor H.g p) (J y)).bilinearComp (fderiv ℝ J y) (fderiv ℝ J y)
  have tz:D.timeActualLip (0:V)=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
  have jz:J 0=z:=by dsimp only [J];rw [tz,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero]
  have target:∀ᶠ y in 𝓝 (0:V),J y∈e.target:=D.other_end_actual_native_near_lip_chart_exact.2.mono (fun _ h=>h.1)
  have law:∀ᶠ y in 𝓝 (0:V),e (F y)=J y:=target.mono (fun _ h=>e.right_inv h)
  have smoothJ:∀ᶠ y in 𝓝 (0:V),ContDiffAt ℝ ∞ J y:=by
    filter_upwards [D.same_box_lip_actual_spatial_time_and_side_near_center] with y h
    exact contDiffAt_const.add (D.frame.contDiff.contDiffAt.comp y (h.2.1.prodMk h.1))
  have read:∀ᶠ y in 𝓝 (0:V),∀u v:V,D.actualAngularLipMetric y u v=G y u v:=by
    filter_upwards [target,law,eventually_eventually_nhds.mpr law,D.the_physical_native_lip_map_and_its_own_actual_metric_are_jointly_smooth_in_one_original_label_germ.1] with y tg written loc smooth
    have src:F y∈e.source:=e.symm.map_source tg
    have ec:ContMDiffAt STModel STModel ∞ e (F y):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using src)
    have eq:(e ∘ F)=ᶠ[𝓝 y] J:=loc
    have column(u:V):fderiv ℝ J y u=chartForward p (F y) (mfderiv I STModel F y u):=by
      have h:=mfderiv_comp_apply y (ec.mdifferentiableAt (by simp)) (smooth.mdifferentiableAt (by simp)) u
      rw [mfderiv_eq_fderiv,eq.fderiv_eq] at h
      exact h
    intro u v
    change H.g (F y) (mfderiv I STModel F y u) (mfderiv I STModel F y v)=chartB (coordTensor H.g p) (J y) (fderiv ℝ J y u) (fderiv ℝ J y v)
    rw [←written,chartB_read_at_source _ p (F y) src,column u,column v,chartBackward_forward p (F y) src,chartBackward_forward p (F y) src]
  have cc:ContinuousAt (fderiv ℝ J) (0:V):=((smoothJ.self_of_nhds.of_le (by simp:(0+1:WithTop ENat)≤∞)).fderiv_right_succ).continuousAt
  have gc:ContinuousAt (chartB (coordTensor H.g p)) (J 0):=(actualChartB_smooth H.g H.g_smooth p).continuousOn.continuousAt ((isOpen_extChartAt_target p).mem_nhds target.self_of_nhds)
  have unit(v:V)(_vv:‖v‖=1):ContinuousAt (fun b:V×V=>G b.1 b.2 b.2) (0,v):=by
    have ft:Tendsto (fun b:V×V=>b.1) (𝓝 ((0:V),v)) (𝓝 (0:V)):=continuous_fst.tendsto _
    have hc:ContinuousAt (fun b:V×V=>fderiv ℝ J b.1) (0,v):=cc.tendsto.comp ft
    have jd:ContinuousAt (fun b:V×V=>fderiv ℝ J b.1 b.2) (0,v):=hc.clm_apply continuousAt_snd
    have gc2:ContinuousAt (fun b:V×V=>chartB (coordTensor H.g p) (J b.1)) (0,v):=gc.tendsto.comp (smoothJ.self_of_nhds.continuousAt.tendsto.comp ft)
    exact (gc2.clm_apply jd).clm_apply jd
  have pos(w:V)(nz:w≠0):0<G 0 w w:=by
    change 0<chartB (coordTensor H.g p) (J 0) (fderiv ℝ J 0 w) (fderiv ℝ J 0 w)
    rw [jz];exact D.same_box_actual_lip_center_is_spacelike w nz
  obtain ⟨a,ap,safe⟩:=one_actual_native_bilinear_screen_remains_positive_on_every_nonzero_direction_in_a_fixed_angular_room_when_its_central_form_is_spacelike G unit pos
  obtain ⟨b,bp,yes⟩:=Metric.nhds_basis_ball.mem_iff.mp read
  refine ⟨min a b,lt_min ap bp,?_⟩
  intro y hy w nw
  have ay:y∈ball (0:V) a:=ball_subset_ball (min_le_left _ _) hy
  have by':y∈ball (0:V) b:=ball_subset_ball (min_le_right _ _) hy
  rw [yes by' w w]
  exact safe y (by simpa only [mem_ball,dist_zero_right] using ay) w nw
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_same_native_screen_metric_read_from_the_genuine_corner_immersion_is_positive_definite_in_all_directions_on_one_full_open_ball_of_original_angles
