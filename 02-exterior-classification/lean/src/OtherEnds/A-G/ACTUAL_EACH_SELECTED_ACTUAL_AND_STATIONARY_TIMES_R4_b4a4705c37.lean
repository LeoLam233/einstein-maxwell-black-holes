import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_ORIGINAL_SPATIAL_CORNER_SURFACE_HAS_A_SINGLE_INTRINSIC_SMOOTH_PHYSICAL_METRIC_ON_THE_REAL_TWO_DIMENSIONAL_LIP_IN_ITS_OWN_NATIVE_LABELS_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_TRUE_SELECTED_DOUBLE_HORIZON_LABEL_HAS_AN_ACTUAL_ALL_ORDERS_ANGULAR_TRANSLATION_FLOW_AND_ITS_CORNER_SURFACE_EVENTS_ARE_EXACTLY_THE_ORIGINAL_STATIONARY_TRANSLATES_FOR_COMMON_SHORT_TIMES_R2
import TOD6_OTHER_END_ACTUAL_A_TRUE_LOCAL_ANGULAR_FLOW_ON_AN_ORIGINAL_PHYSICAL_SECTION_PRESERVES_THE_SAME_INDUCED_METRIC_AT_ALL_NEARBY_LABELS_AND_TIMES_ON_A_SINGLE_OPEN_GERM_R3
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

theorem ClassificationInput.each_original_double_horizon_edge_carries_its_genuine_smooth_metric_and_the_true_stationary_angular_flow_is_a_local_isometry_throughout_one_common_product_germ
    [MeasurableSpace M] [BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S)) (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hp:l.point∈H.HplusClosed) (hm:l.point∈H.HminusClosed):
    ∃D:H.OriginalOneSideCornerJetBox l.point,FutureTimelike H.g H.timeDirection l.point (chartBackward l.point l.point (D.frame (1,0))) ∧
      ∃P:OriginalCornerTransversePlane D.axis × ℝ → OriginalCornerTransversePlane D.axis,
      (∀ᶠ a in 𝓝 ((0:OriginalCornerTransversePlane D.axis),(0:ℝ)),ContDiffAt ℝ ∞ P a ∧ D.actualAngularLipImmersion (P a)=H.flow.eval a.2 (D.actualAngularLipImmersion a.1)) ∧
      ∀ᶠ a in 𝓝 ((0:OriginalCornerTransversePlane D.axis),(0:ℝ)),∀u v:OriginalCornerTransversePlane D.axis,
        D.actualAngularLipMetric (P a) (fderiv ℝ (fun b=>P (b,a.2)) a.1 u) (fderiv ℝ (fun b=>P (b,a.2)) a.1 v)=D.actualAngularLipMetric a.1 u v:=by
  obtain ⟨D,fut,_,d,dp,P,R⟩:=H.every_genuine_selected_corner_label_has_its_own_jointly_smooth_angular_flow_whose_entire_local_orbits_are_the_actual_stationary_translates_of_the_same_physical_corner_surface l hp hm
  let V:=OriginalCornerTransversePlane D.axis
  let Q:=D.actualAngularLipImmersion
  have mem:(0:V)∈ball 0 d:=mem_ball_self dp
  have zi:(0:ℝ)∈Ioo (-d) d:=⟨neg_lt_zero.mpr dp,dp⟩
  have p0:P ((0:V),0)=0:=(R 0 mem).1
  have in1:∀ᶠ a in 𝓝 ((0:V),(0:ℝ)),a.1∈ball (0:V) d:=(continuous_fst.tendsto ((0:V),(0:ℝ))).eventually (ball_mem_nhds 0 dp)
  have in2:∀ᶠ a in 𝓝 ((0:V),(0:ℝ)),a.2∈Ioo (-d) d:=(continuous_snd.tendsto ((0:V),(0:ℝ))).eventually (isOpen_Ioo.mem_nhds zi)
  have germ:∀ᶠ a in 𝓝 ((0:V),(0:ℝ)),ContDiffAt ℝ ∞ P a ∧ Q (P a)=H.flow.eval a.2 (Q a.1):=by
    filter_upwards [in1,in2] with a ax atime
    obtain ⟨smooth,_,eq⟩:=(R a.1 ax).2 a.2 atime
    exact ⟨smooth,eq⟩
  have sm:=D.the_physical_native_lip_map_and_its_own_actual_metric_are_jointly_smooth_in_one_original_label_germ.1
  have qd:∀ᶠ a in 𝓝 (0:V),MDifferentiableAt 𝓘(ℝ,V) STModel Q a:=sm.mono (fun _ h=>h.mdifferentiableAt (by simp))
  have gd:∀ᶠ a in 𝓝 ((0:V),(0:ℝ)),DifferentiableAt ℝ P a ∧ Q (P a)=H.flow.eval a.2 (Q a.1):=germ.mono (fun _ h=>⟨h.1.differentiableAt (by simp),h.2⟩)
  exact ⟨D,fut,P,germ,H.a_joint_local_angular_flow_realized_by_the_original_stationary_motion_on_a_genuine_immersed_physical_section_is_a_local_isometry_of_its_actual_screen_metric_on_one_full_product_germ Q P 0 qd p0 gd⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.each_original_double_horizon_edge_carries_its_genuine_smooth_metric_and_the_true_stationary_angular_flow_is_a_local_isometry_throughout_one_common_product_germ
