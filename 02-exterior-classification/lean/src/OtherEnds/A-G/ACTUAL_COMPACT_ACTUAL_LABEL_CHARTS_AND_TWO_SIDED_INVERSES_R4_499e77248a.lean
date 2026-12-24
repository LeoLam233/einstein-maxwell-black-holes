import TOD6_OTHER_END_ACTUAL_A_FINITE_CLOSED_COVER_OF_A_COMPACT_LABEL_COMPONENT_GLUES_THE_ACTUAL_LOCAL_GENERATOR_MOTIONS_AND_PRODUCES_ONE_UNIFORM_GROUP_LAW_FOR_THE_WHOLE_COMPONENT_R2
import TOD6_OTHER_END_ACTUAL_UNIFORM_LOCAL_INDUCED_GENERATOR_LABEL_ACTION_ON_AN_ORIGINAL_COMPACT_COMPONENT_HAS_UNIQUE_ALL_REAL_TIMES_BY_COMMON_SUBDIVISION_R2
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

theorem the_actual_cocyclic_local_generator_angle_flows_on_one_compact_component_generate_a_global_real_action_and_intrinsically_invertible_motion_at_each_time_with_exact_original_local_chart_germs
    {X ι:Type*} [TopologicalSpace X] [CompactSpace X] [Finite ι] (C:ι→Set X) (cc:∀i,IsClosed (C i)) (cover:∀x:X,∃i,x∈C i)
    (F:ι→ℝ×X→X) (zero:∀i x,x∈C i→F i (0,x)=x)
    (regular:∀i x,x∈C i→ContinuousAt (F i) (0,x))
    (overlap:∀i j x,x∈C i→x∈C j→∀ᶠ b in 𝓝 ((0:ℝ),x),F i b=F j b)
    (law:∀i x,x∈C i→∀ᶠ b in 𝓝 (((0:ℝ),(0:ℝ)),x),F i (b.1.1+b.1.2,b.2)=F i (b.1.1,F i (b.1.2,b.2))):
    ∃P:ℝ→X→X,(∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      (∀s x,P (-s) (P s x)=x ∧ P s (P (-s) x)=x) ∧
      ∀i x,x∈C i→(fun b:ℝ×X=>P b.1 b.2)=ᶠ[𝓝 ((0:ℝ),x)]F i:=by
  obtain ⟨L,d,dp,z,germ,add⟩:=actual_local_generator_label_motions_on_a_finite_closed_cover_glue_to_one_action_germ_with_a_uniform_composition_radius_on_the_original_compact_surface C cc cover F zero regular overlap law
  let Φ:ℝ→Function.End X:=fun t x=>L (t,x)
  have z₀:Φ 0=1:=funext z
  have A:∀s t:ℝ,|s|<d→|t|<d→|s+t|<d→Φ (s+t)=Φ s*Φ t:=fun s t hs ht _=>funext (add s t hs ht)
  obtain ⟨P,p₀,pa,near,_,_⟩:=a_single_uniform_local_real_time_action_on_an_actual_compact_component_extends_uniquely_to_all_real_times_by_native_common_subdivision_without_a_global_completeness_assumption Φ d dp z₀ A
  have at0(x:X):P 0 x=x:=by rw [p₀];rfl
  have act(s t:ℝ)(x:X):P (s+t) x=P s (P t x):=congrFun (pa s t) x
  refine ⟨P,at0,act,?_,?_⟩
  · intro s x
    constructor
    · rw [←act,neg_add_cancel];exact at0 x
    · rw [←act,add_neg_cancel];exact at0 x
  · intro i x hx
    have nb:∀ᶠ t:ℝ in 𝓝 0,|t|<d:=by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) dp] with t ht
      simpa only [mem_ball,Real.dist_eq,sub_zero] using ht
    filter_upwards [(continuous_fst.tendsto ((0:ℝ),x)).eventually nb,germ i x hx] with b hb original
    exact (congrFun (near b.1 hb) b.2).trans original
end
end EMClassification
#print axioms EMClassification.the_actual_cocyclic_local_generator_angle_flows_on_one_compact_component_generate_a_global_real_action_and_intrinsically_invertible_motion_at_each_time_with_exact_original_local_chart_germs
