import TOD6_OTHER_END_ACTUAL_BOTH_OUTGOING_GENERATOR_COORDINATE_FAMILIES_AT_AN_ACTUAL_SELECTED_CORNER_HAVE_TRUE_SMOOTH_PHYSICAL_EMBEDDINGS_WITH_THE_CORRECT_NATIVE_NULL_CLOCK_AND_THE_SAME_REAL_BOUNDARY_IMMERSION_R5
import TOD6_OTHER_END_ACTUAL_ON_EVERY_GENUINE_ONE_SIDED_PHYSICAL_HORIZON_FLOW_ROOM_THE_ORIGINAL_SCREEN_METRIC_OF_ALL_TRANSVERSE_COLUMNS_EQUALS_ITS_TRUE_CORNER_RESTRICTION_UP_TO_AND_INCLUDING_THE_ENDPOINT_R3
import TOD6_OTHER_END_ACTUAL_THE_TRUE_UNREVERSED_METRIC_ON_THE_PAST_OUTGOING_HALF_SHEET_ALSO_EQUALS_ITS_OWN_COMMON_CORNER_SCREEN_AT_THE_ENDPOINT_WITHOUT_A_PAST_SIDE_CONTINUATION_R3
import TOD6_OTHER_END_ACTUAL_THE_METRIC_AT_ZERO_NATIVE_AXIS_TIME_IS_THE_ACTUAL_CORNER_IMMERSION_METRIC_IN_BOTH_ANGULAR_SLOTS_ON_A_SINGLE_GERM_OF_TRUE_LABELS_R2
import TOD6_OTHER_END_ACTUAL_THE_NATIVE_CLOCK_COLUMN_OF_ANY_TRUE_ANGULAR_AND_TIME_PRODUCT_IN_A_SMOOTH_SPACETIME_FAMILY_EQUALS_THE_VELOCITY_OF_THE_VERY_SAME_FIXED_ANGLE_CURVE_WITH_NO_UNIT_RESCALING_R3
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.both_actual_original_horizon_faces_transport_the_same_true_corner_lip_metric_to_their_positive_collars_without_continuing_either_horizon_through_the_wrong_side
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (upper:Bool):
    let V:=OriginalCornerTransversePlane D.axis
    let face:=if upper then H.Hplus else H.Hminus
    ∃(F:V×ℝ→M)(r:ℝ),0<r ∧
      (∀ᶠ a in 𝓝 (0:V×ℝ),ContMDiffAt 𝓘(ℝ,V×ℝ) STModel ∞ F a) ∧
      (∀ᶠ y in 𝓝 (0:V),F (y,0)=D.actualAngularLipImmersion y) ∧
      ∀y∈ball (0:V) r,∀t∈Icc 0 r,(0<t→F (y,t)∈face) ∧
        ∀u v:V,H.g (F (y,t)) (mfderiv 𝓘(ℝ,V×ℝ) STModel F (y,t) (u,0)) (mfderiv 𝓘(ℝ,V×ℝ) STModel F (y,t) (v,0))=D.actualAngularLipMetric y u v:=by
  intro V face
  let e:=extChartAt STModel p
  let closed:=if upper then H.HplusClosed else H.HminusClosed
  let I:=𝓘(ℝ,V×ℝ)
  obtain ⟨J,_,_,lip,geo⟩:=D.each_outgoing_true_corner_sheet_realizes_a_joint_smooth_native_spacetime_family_equal_to_the_same_lip_at_time_zero_and_having_its_true_nonzero_null_velocities_and_ordinary_visibility_at_every_positive_time future upper
  let F:=e.symm ∘ J
  have smooth:∀ᶠ a in 𝓝 (0:V×ℝ),ContMDiffAt I STModel ∞ F a:=geo.mono fun _ j=>j.2.2.1
  have baseline:∀ᶠ y in 𝓝 (0:V),F (y,0)=D.actualAngularLipImmersion y:=lip.mono fun _ h=>h.2
  have anchor:=the_zero_time_angular_metric_of_a_real_sheet_is_exactly_the_metric_of_the_genuine_joint_lip_immersion_to_which_its_zero_section_agrees_as_an_event_germ H F D.actualAngularLipImmersion 0 baseline (smooth.mono fun _ h=>h.mdifferentiableAt (by simp))
  have cert:∀ᶠ b in 𝓝 (0:V×ℝ),ContMDiffAt I STModel ∞ F b ∧
      (0<b.2→F b∈face ∧ F b∈closed ∧ let L:=mfderiv I STModel F b
        H.g (F b) (L (0,1)) (L (0,1))=0):=by
    filter_upwards [geo] with b j
    have sm:ContMDiffAt I STModel ∞ F b:=j.2.2.1
    refine ⟨sm,?_⟩
    intro pos
    obtain ⟨inside,_,_,nn⟩:=j.2.2.2 pos
    have fd:F b∈face:=inside
    have inC:F b∈closed:=by cases upper <;> exact fd.1
    have w:=the_native_last_clock_column_of_a_joint_physical_sheet_chart_is_its_own_unrescaled_intrinsic_fixed_angle_spacetime_velocity F b.1 b.2 (sm.mdifferentiableAt (by simp))
    refine ⟨fd,inC,?_⟩
    change H.g (F b) (mfderiv I STModel F b (0,1)) (mfderiv I STModel F b (0,1))=0
    rw [←w];exact nn
  obtain ⟨s,sp,sup⟩:=Metric.nhds_basis_ball.mem_iff.mp cert
  obtain ⟨d,dp,dom⟩:=Metric.nhds_basis_ball.mem_iff.mp anchor
  let r:=min s d/2
  have rp:0<r:=div_pos (lt_min sp dp) (by norm_num)
  have rs:r<s:=by dsimp [r];linarith [min_le_left s d]
  have rd:r<d:=by dsimp [r];linarith [min_le_right s d]
  have inBox(y:V)(hy:y∈ball 0 r)(t:ℝ)(ht:t∈Icc 0 r):(y,t)∈ball (0:V×ℝ) s:=by
    change max (dist y 0) (dist t 0)<s
    have yy:dist y 0<r:=hy
    refine max_lt_iff.mpr ⟨yy.trans rs,?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans_lt rs
  refine ⟨F,r,rp,smooth,baseline,?_⟩
  intro y hy
  have openG(t:ℝ)(ht:t∈Icc 0 r):∀ᶠ b in 𝓝 (y,t),b∈ball (0:V×ℝ) s:=isOpen_ball.mem_nhds (inBox y hy t ht)
  have localS(t:ℝ)(ht:t∈Icc 0 r):∀ᶠ b in 𝓝 (y,t),ContMDiffAt I STModel ∞ F b:=(openG t ht).mono (fun _ hb=>(sup hb).1)
  have info(t:ℝ)(ht:t∈Ioo 0 r):F (y,t)∈face ∧
      ∀ᶠ b in 𝓝 (y,t),F b∈closed ∧ let L:=mfderiv I STModel F b
        H.g (F b) (L (0,1)) (L (0,1))=0:=by
    have hr:Icc 0 r⊆Icc 0 r:=Subset.rfl
    have hc:=Ioo_subset_Icc_self ht
    refine ⟨((sup (inBox y hy t hc)).2 ht.1).1,?_⟩
    have pos:∀ᶠ b:V×ℝ in 𝓝 (y,t),0<b.2:=(continuous_snd.tendsto (y,t)).eventually (isOpen_Ioi.mem_nhds ht.1)
    filter_upwards [pos,openG t hc] with b hbs wb
    exact ((sup wb).2 hbs).2
  let g:=fun t:ℝ=>fun u v:V×ℝ=>H.g (F (y,t)) (mfderiv I STModel F (y,t) u) (mfderiv I STModel F (y,t) v)
  have all:∀t∈Icc 0 r,∀u v:V×ℝ,g t u v=g 0 u v:=by
    cases upper
    · exact H.the_real_past_ordinary_half_sheet_transports_the_original_unreversed_screen_tensor_in_all_columns_right_to_its_own_true_corner_endpoint F y r localS info
    · exact H.a_smooth_sheet_family_that_is_physically_ordinary_only_on_its_open_positive_half_carries_the_same_actual_metric_in_all_native_columns_as_at_its_real_corner_endpoint F y r localS info
  intro t ht
  refine ⟨fun h=>((sup (inBox y hy t ht)).2 h).1,?_⟩
  intro u v
  exact (all t ht (u,0) (v,0)).trans (dom (ball_subset_ball rd.le hy) u v)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.both_actual_original_horizon_faces_transport_the_same_true_corner_lip_metric_to_their_positive_collars_without_continuing_either_horizon_through_the_wrong_side
