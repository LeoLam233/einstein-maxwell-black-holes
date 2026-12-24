import TOD6_OTHER_END_ACTUAL_C30R_THE_REAL_LOCAL_ACTION_ON_A_SELECTED_ORDINARY_EDGE_CHART_IS_ITS_OWN_RECONSTRUCTION_OF_THE_ANGULAR_READING_OF_THE_ORIGINAL_STATIONARY_FLOW_R6
import TOD6_OTHER_END_ACTUAL_C30R_ONE_OPEN_AMBIENT_WINDOW_OF_EVERY_TRUE_ORDINARY_SOURCE_HORIZON_OWNS_THE_POINTWISE_TARGET_INDEPENDENT_STATIONARY_LABEL_CONGRUENCE_ON_ALL_ITS_PHYSICAL_EVENTS_R7
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
universe uEdge
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem OriginalNormalizedSmoothNullLeafRoom.two_actual_local_steps_on_a_selected_ordinary_edge_coincide_as_germs_at_every_common_point_by_the_original_stationary_label_congruence
    {H:ClassificationInput (M:=M) (S:=S)} {p p':M}
    (A:OriginalNormalizedSmoothNullLeafRoom H p)(B:OriginalNormalizedSmoothNullLeafRoom H p')
    {X:Type uEdge}[TopologicalSpace X](q:X→M)(qc:Continuous q)(onH:∀x,q x∈H.HplusClosed)
    (e f:OpenPartialHomeomorph X (ℝ×ℝ))(ar:∀x∈e.source,(A.read (q x)).2.1=e x)(br:∀x∈f.source,(B.read (q x)).2.1=f x)
    (x:X)(he:x∈e.source)(hf:x∈f.source)(wa:ContinuousAt A.read (q x))(wb:ContinuousAt B.read (q x))
    (inB:q x∈B.domain)(law:
      ∀{q':M}(B:OriginalNormalizedSmoothNullLeafRoom H q')(s₀:ℝ),H.flow.eval s₀ (q x)∈B.domain→
      ∀{Y:Type uEdge}{f:Filter Y}(x₁ x₂:Y→M)(s:Y→ℝ),
        Tendsto x₁ f (𝓝 (q x))→Tendsto x₂ f (𝓝 (q x))→Tendsto s f (𝓝 s₀)→
        (∀ᶠ u in f,x₁ u∈H.HplusClosed ∧ x₂ u∈H.HplusClosed ∧ (A.read (x₁ u)).2.1=(A.read (x₂ u)).2.1)→
        ∀ᶠ u in f,(B.read (H.flow.eval (s u) (x₁ u))).2.1=(B.read (H.flow.eval (s u) (x₂ u))).2.1):
    A.actualSelectedOrdinaryStep q e=ᶠ[𝓝 ((0:ℝ),x)]B.actualSelectedOrdinaryStep q f:=by
  let P:=A.actualSelectedOrdinaryStep q e;let Q:=B.actualSelectedOrdinaryStep q f
  let I:=fun w:ℝ×X=>H.flow.eval w.1 (q w.2)
  have zero:I (0,x)=q x:=H.flow.zero _
  have ti:Tendsto I (𝓝 (0,x)) (𝓝 (q x)):=zero ▸ (H.flow_smooth.continuous.comp (continuous_fst.prodMk (qc.comp continuous_snd))).continuousAt.tendsto
  obtain ⟨z,cc,rr⟩:=A.using_the_original_physical_stationary_translate_and_the_same_selected_ordinary_edge_chart_gives_a_jointly_continuous_native_step_and_its_exact_receiving_angular_coordinate q qc e ar x he wa
  obtain ⟨_,_,qq⟩:=B.using_the_original_physical_stationary_translate_and_the_same_selected_ordinary_edge_chart_gives_a_jointly_continuous_native_step_and_its_exact_receiving_angular_coordinate q qc f br x hf wb
  have tp:Tendsto P (𝓝 (0,x)) (𝓝 x):=by
    have now:Tendsto P (𝓝 (0,x)) (𝓝 (P (0,x))):=cc.tendsto
    have at0:P (0,x)=x:=z
    rw [at0] at now
    exact now
  have agree:=law B 0 ((H.flow.zero (q x)).symm ▸ inB) (Y:=ℝ×X) (f:=𝓝 ((0:ℝ),x)) (q∘P) I (fun _=>0) ((qc.tendsto x).comp tp) ti tendsto_const_nhds (rr.mono (fun w h=>⟨onH _,H.actual_Hplus_closed_stationary w.1 (onH w.2),h.2.2⟩))
  have remains:∀ᶠ w in 𝓝 ((0:ℝ),x),P w∈f.source:=tp.eventually (show ∀ᶠ a in 𝓝 x,a∈f.source from f.open_source.mem_nhds hf)
  filter_upwards [agree,remains,qq] with w eqn inside got
  have eqB:(B.read (q (P w))).2.1=(B.read (I w)).2.1:=by simpa only [H.flow.zero,Function.comp_apply] using eqn
  exact f.injOn inside got.1 (((br _ inside).symm.trans eqB).trans got.2.1.symm)
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.two_actual_local_steps_on_a_selected_ordinary_edge_coincide_as_germs_at_every_common_point_by_the_original_stationary_label_congruence
