import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_NULL_ARC_IN_ONE_ORIGINAL_ORDINARY_SPACETIME_ROOM_HAS_IDENTICAL_ANGULAR_LABELS_AT_ITS_ACTUAL_PHYSICAL_ENDPOINTS_USING_ONLY_THE_ORIGINAL_METRIC_AND_VELOCITY_R5
import TOD6_ACTUAL_HORIZON_CLOSED_STATIONARY_GERM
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

theorem ClassificationInput.ActualHorizonGraphBox.the_actual_stationary_flow_sends_true_generator_segments_to_one_label_in_every_target_ordinary_room_before_constructing_an_angular_action
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M}
    (D:H.ActualHorizonGraphBox p V) (rig:D.OriginalSmoothPhysicalHorizon)
    (W:SpaceTimeModel→OriginalGeneratorTubeParameters) (ws:ContDiffAt ℝ (1+1) W 0)
    (speed:let e:=extChartAt STModel p
      let f:=horizonActualGraphDefining D.b
      let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
      ∀ᶠ y:SpaceTimeModel in 𝓝 0,f y=0→fderiv ℝ W y (chartGradient G f y)=(1,(0,0))):
    let e:=extChartAt STModel p
    let label:=fun q:M=>(W (D.L.symm (e q-e p))).2.1
    ∃ O:Set M,IsOpen O ∧ p∈O ∧ ∀(s a b:ℝ),a≤b→∀(γ:ℝ→M),
      ContinuousOn γ (Icc a b)→MapsTo (H.flow.eval s ∘ γ) (Icc a b) O→MapsTo γ (Icc a b) H.HplusClosed→
      (∀t∈Ioo a b,MDifferentiableAt RModel STModel γ t ∧ H.g (γ t) (velocity γ t) (velocity γ t)=0)→
      label (H.flow.eval s (γ b))=label (H.flow.eval s (γ a)):=by
  obtain ⟨O,op,mem,arc⟩:=D.two_physical_events_joined_by_any_original_null_arc_in_one_actual_ordinary_room_have_the_same_genuine_generator_label rig W ws speed
  refine ⟨O,op,mem,?_⟩
  intro s a b ab γ cont box sheet vel
  let A:=H.flow.eval s
  have c:Continuous A:=(H.metric_stationary s).1.continuous
  have d(q:M):MDifferentiableAt STModel STModel A q:=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
  apply arc a b ab (A ∘ γ) (c.comp_continuousOn cont) box (fun _ ht=>H.actual_Hplus_closed_stationary s (sheet ht))
  intro t ht
  obtain ⟨ct,n⟩:=vel t ht
  have v:velocity (A ∘ γ) t=mfderiv STModel STModel A (γ t) (velocity γ t):=by
    unfold velocity
    rw [mfderiv_comp t (d _) ct]
    rfl
  refine ⟨(d _).comp t ct,?_⟩
  rw [v]
  exact ((H.metric_stationary s).2 (γ t) (velocity γ t) (velocity γ t)).symm.trans n
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.the_actual_stationary_flow_sends_true_generator_segments_to_one_label_in_every_target_ordinary_room_before_constructing_an_angular_action
