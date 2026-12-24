import TOD6_OTHER_END_ACTUAL_C30R_ACTUAL_HORIZON_EVENTS_IN_ONE_OPEN_ORDINARY_NEIGHBORHOOD_AND_EACH_OFF_CENTER_GERM_ARE_RECONSTRUCTED_BY_THAT_SAME_PHYSICAL_NATIVE_TIME_AND_ANGLE_READER_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_ACTUAL_ORDINARY_GENERATOR_SLAB_DESCENDS_SIMULTANEOUSLY_IN_THE_PHYSICAL_RECEIVING_LABEL_FOR_AN_OPEN_INTERVAL_OF_STATIONARY_TIMES_AROUND_EVERY_OFF_CENTER_TRANSLATION_R4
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

theorem OriginalNormalizedSmoothNullLeafRoom.a_common_source_angular_label_of_two_genuine_ordinary_horizon_events_gives_one_common_target_label_under_jointly_varying_true_stationary_translates_without_postulating_a_global_quotient_flow
    {H:ClassificationInput (M:=M) (S:=S)} {p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus):
    let J:=A.actualTimeAngleSweep
    ∀ᶠ c:OriginalOneSheetWidePlane in 𝓝 0,∀{q:M}(B:OriginalNormalizedSmoothNullLeafRoom H q)(s₀:ℝ),
      H.flow.eval s₀ (J c)∈B.domain→∀{X:Type*}{f:Filter X}(x₁ x₂:X→M)(s:X→ℝ),
      Tendsto x₁ f (𝓝 (J c))→Tendsto x₂ f (𝓝 (J c))→Tendsto s f (𝓝 s₀)→
      (∀ᶠ x in f,x₁ x∈H.HplusClosed ∧ x₂ x∈H.HplusClosed ∧ (A.read (x₁ x)).2.1=(A.read (x₂ x)).2.1)→
      ∀ᶠ x in f,(B.read (H.flow.eval (s x) (x₁ x))).2.1=(B.read (H.flow.eval (s x) (x₂ x))).2.1:=by
  intro J
  let R:=fun x:M=>((A.read x).1,(A.read x).2.1)
  have raw:=A.the_same_original_ordinary_time_and_angle_reader_reconstructs_every_true_nearby_horizon_event_and_is_continuous_at_all_nearby_receiving_centers ord
  have laws:=A.in_a_single_actual_open_source_room_independent_of_all_receiving_charts_every_nearby_stationary_time_takes_a_full_original_common_generator_slab_into_one_receiving_generator_label ord
  filter_upwards [raw,laws] with c rc law
  intro q B s₀ enter X f x₁ x₂ s t₁ t₂ st same
  obtain ⟨r,hr,rows⟩:=law B s₀ enter
  have rt:Tendsto R (𝓝 (J c)) (𝓝 c):=by
    have raw:Tendsto R (𝓝 (J c)) (𝓝 (R (J c))):=rc.2.1.tendsto
    have eq:R (J c)=c:=rc.1
    rwa [eq] at raw
  have time:∀ᶠ a:ℝ in 𝓝 c.1,a∈Ioo (c.1-r) (c.1+r):=Ioo_mem_nhds (by linarith) (by linarith)
  have ang:∀ᶠ y:ℝ×ℝ in 𝓝 c.2,y∈ball c.2 r:=isOpen_ball.mem_nhds (mem_ball_self hr)
  have clock:∀ᶠ t:ℝ in 𝓝 s₀,t∈ball s₀ r:=isOpen_ball.mem_nhds (mem_ball_self hr)
  have w₁:=rt.comp t₁;have w₂:=rt.comp t₂
  filter_upwards [st.eventually clock,((continuous_fst.tendsto c).comp w₁).eventually time,((continuous_fst.tendsto c).comp w₂).eventually time,((continuous_snd.tendsto c).comp w₁).eventually ang,((continuous_snd.tendsto c).comp w₂).eventually ang,t₁.eventually rc.2.2,t₂.eventually rc.2.2,same] with x a b d y v h₁ h₂ eqn
  let z:=s x;let P:=fun w:M=>(B.read (H.flow.eval z w)).2.1
  have h₃:(R (x₁ x)).2=(R (x₂ x)).2:=eqn.2.2
  calc
    P (x₁ x)=P (J (R (x₁ x))):=congrArg P (h₁ eqn.1).symm
    _=P (J (c.1,(R (x₁ x)).2)):=rows z a _ y _ b
    _=P (J (c.1,(R (x₂ x)).2)):=congrArg (fun i=>P (J (c.1,i))) h₃
    _=P (J (R (x₂ x))):=(rows z a _ v _ d).symm
    _=P (x₂ x):=congrArg P (h₂ eqn.2.1)
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.a_common_source_angular_label_of_two_genuine_ordinary_horizon_events_gives_one_common_target_label_under_jointly_varying_true_stationary_translates_without_postulating_a_global_quotient_flow
