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

theorem OriginalNormalizedSmoothNullLeafRoom.the_actual_open_chart_step_on_the_ordinary_finite_edge_has_its_own_two_time_group_law_as_a_germ_by_transport_of_the_true_original_null_generator_equivalence
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)
    {X:Type uEdge}[TopologicalSpace X](q:X→M)(qc:Continuous q)(onH:∀x,q x∈H.HplusClosed)
    (e:OpenPartialHomeomorph X (ℝ×ℝ))(read:∀x∈e.source,(A.read (q x)).2.1=e x)
    (x:X)(hx:x∈e.source)(rc:ContinuousAt A.read (q x))(own:q x∈A.domain)(law:
      ∀{q':M}(B:OriginalNormalizedSmoothNullLeafRoom H q')(s₀:ℝ),H.flow.eval s₀ (q x)∈B.domain→
      ∀{Y:Type uEdge}{f:Filter Y}(x₁ x₂:Y→M)(s:Y→ℝ),
        Tendsto x₁ f (𝓝 (q x))→Tendsto x₂ f (𝓝 (q x))→Tendsto s f (𝓝 s₀)→
        (∀ᶠ u in f,x₁ u∈H.HplusClosed ∧ x₂ u∈H.HplusClosed ∧ (A.read (x₁ u)).2.1=(A.read (x₂ u)).2.1)→
        ∀ᶠ u in f,(B.read (H.flow.eval (s u) (x₁ u))).2.1=(B.read (H.flow.eval (s u) (x₂ u))).2.1):
    let P:=A.actualSelectedOrdinaryStep q e
    ∀ᶠ b:(ℝ×ℝ)×X in 𝓝 (((0:ℝ),(0:ℝ)),x),P (b.1.1+b.1.2,b.2)=P (b.1.1,P (b.1.2,b.2)):=by
  intro P
  let D:=(ℝ×ℝ)×X;let c:D:=((0,0),x)
  let T:=fun b:D=>(b.1.2,b.2);let S:=fun b:D=>b.1.1;let U:=fun b:D=>(b.1.1+b.1.2,b.2)
  let I:=fun w:ℝ×X=>H.flow.eval w.1 (q w.2)
  have hz:I (0,x)=q x:=H.flow.zero _
  have ti:Tendsto I (𝓝 (0,x)) (𝓝 (q x)):=hz ▸ (H.flow_smooth.continuous.comp (continuous_fst.prodMk (qc.comp continuous_snd))).continuousAt.tendsto
  obtain ⟨z,pc,ev⟩:=A.using_the_original_physical_stationary_translate_and_the_same_selected_ordinary_edge_chart_gives_a_jointly_continuous_native_step_and_its_exact_receiving_angular_coordinate q qc e read x hx rc
  have Tt:Tendsto T (𝓝 c) (𝓝 (0,x)):=(continuous_fst.snd.prodMk continuous_snd).tendsto c
  have St:Tendsto S (𝓝 c) (𝓝 0):=continuous_fst.fst.tendsto c
  have Ut:Tendsto U (𝓝 c) (𝓝 (0,x)):=by
    have u0:U c=(0,x):=Prod.ext (zero_add _) rfl
    exact u0 ▸ ((continuous_fst.fst.add continuous_fst.snd).prodMk continuous_snd).tendsto c
  have Pt:Tendsto P (𝓝 (0,x)) (𝓝 x):=by
    have now:Tendsto P (𝓝 (0,x)) (𝓝 (P (0,x))):=pc.tendsto
    have at0:P (0,x)=x:=z
    rw [at0] at now
    exact now
  have both:=law A 0 ((H.flow.zero (q x)).symm ▸ own) (Y:=D) (f:=𝓝 c) (q∘P∘T) (I∘T) S (((qc.tendsto x).comp Pt).comp Tt) (ti.comp Tt) St ((Tt.eventually ev).mono (fun b h=>⟨onH _,H.actual_Hplus_closed_stationary b.1.2 (onH b.2),h.2.2⟩))
  have vt:Tendsto (fun b:D=>(S b,P (T b))) (𝓝 c) (𝓝 ((0:ℝ),x)):=St.prodMk_nhds (Pt.comp Tt)
  filter_upwards [Ut.eventually ev,vt.eventually ev,both] with b hu hv equal
  have raw:(A.read (I (S b,P (T b)))).2.1=(A.read (I (U b))).2.1:=by
    change (A.read (H.flow.eval b.1.1 (q (P (T b))))).2.1=(A.read (H.flow.eval (b.1.1+b.1.2) (q b.2))).2.1
    rw [H.flow.add];exact equal
  exact e.injOn hu.1 hv.1 ((hu.2.1.trans raw.symm).trans hv.2.1.symm)
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_actual_open_chart_step_on_the_ordinary_finite_edge_has_its_own_two_time_group_law_as_a_germ_by_transport_of_the_true_original_null_generator_equivalence
