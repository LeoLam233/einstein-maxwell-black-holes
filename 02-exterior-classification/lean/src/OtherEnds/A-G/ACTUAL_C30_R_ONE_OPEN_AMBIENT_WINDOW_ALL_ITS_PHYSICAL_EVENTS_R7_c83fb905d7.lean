import TOD6_OTHER_END_ACTUAL_C30R_ORDINARY_CHART_AGREEMENT_OF_THE_ACTUAL_ORIGINAL_EVENT_LABELS_IS_PRESERVED_BY_VARYING_KILLING_TRANSLATIONS_AT_ANY_RECEIVING_CHART_WHERE_THE_TRUE_TRANSLATED_CENTER_LIES_R6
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

namespace OriginalNormalizedSmoothNullLeafRoom
def actualUniversalStationaryCongruenceAt
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(m:M):Prop:=
  ∀{p':M}(B:OriginalNormalizedSmoothNullLeafRoom H p')(s₀:ℝ),H.flow.eval s₀ m∈B.domain→
    ∀{X:Type*}{f:Filter X}(x₁ x₂:X→M)(s:X→ℝ),
      Tendsto x₁ f (𝓝 m)→Tendsto x₂ f (𝓝 m)→Tendsto s f (𝓝 s₀)→
      (∀ᶠ x in f,x₁ x∈H.HplusClosed ∧ x₂ x∈H.HplusClosed ∧ (A.read (x₁ x)).2.1=(A.read (x₂ x)).2.1)→
      ∀ᶠ x in f,(B.read (H.flow.eval (s x) (x₁ x))).2.1=(B.read (H.flow.eval (s x) (x₂ x))).2.1

theorem one_physical_open_neighborhood_of_its_ordinary_center_pays_the_real_stationary_label_congruence_for_every_target_and_for_every_horizon_event_in_it
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus):
    ∃O:Set M,IsOpen O ∧ p∈O ∧ O⊆A.domain ∧
      ∀x∈O,ContinuousAt A.read x ∧ (x∈H.HplusClosed→A.actualUniversalStationaryCongruenceAt x):=by
  let R:=fun x:M=>((A.read x).1,(A.read x).2.1)
  have rt:Tendsto R (𝓝 p) (𝓝 (0:OriginalOneSheetWidePlane)):=by
    have z:R p=0:=congrArg (fun a:OriginalGeneratorTubeParameters=>(a.1,a.2.1)) A.read_center
    exact z ▸ (A.smooth_read.self_of_nhds.continuousAt.fst.prodMk A.smooth_read.self_of_nhds.continuousAt.snd.fst).tendsto
  have cone:=A.a_common_source_angular_label_of_two_genuine_ordinary_horizon_events_gives_one_common_target_label_under_jointly_varying_true_stationary_translates_without_postulating_a_global_quotient_flow ord
  have inv:=A.the_same_original_ordinary_time_and_angle_reader_reconstructs_every_true_nearby_horizon_event_and_is_continuous_at_all_nearby_receiving_centers ord
  have center:A.actualTimeAngleSweep (0:OriginalOneSheetWidePlane)=p:=A.to_zero
  have loc:∀ᶠ x in 𝓝 p,x∈H.HplusClosed→A.actualTimeAngleSweep (R x)=x:=by
    have h:=inv.self_of_nhds.2.2
    rw [show A.actualTimeAngleSweep (0:OriginalOneSheetWidePlane)=p from center] at h
    exact h
  have dom:∀ᶠ x in 𝓝 p,x∈A.domain:=A.open_domain.mem_nhds A.center_mem
  obtain ⟨O,sub,op,or⟩:=_root_.mem_nhds_iff.mp ((rt.eventually cone).and (loc.and (A.smooth_read.and dom)))
  refine ⟨O,op,or,fun x hx=>(sub hx).2.2.2,?_⟩
  intro x hx
  obtain ⟨all,own,rd,_⟩:=sub hx
  refine ⟨rd.continuousAt,fun h=>?_⟩
  rw [←own h]
  exact all
end OriginalNormalizedSmoothNullLeafRoom
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.one_physical_open_neighborhood_of_its_ordinary_center_pays_the_real_stationary_label_congruence_for_every_target_and_for_every_horizon_event_in_it
