import TOD6_OTHER_END_ACTUAL_EVERY_SMOOTH_ACTUAL_LABEL_MAP_INTERTWINING_TWO_GENUINE_CORNER_OR_SECTION_IMMERSIONS_WITH_THE_ORIGINAL_KILLING_TRANSLATION_PRESERVES_THEIR_TRUE_PULLBACK_METRICS_POINTWISE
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

theorem ClassificationInput.a_joint_local_angular_flow_realized_by_the_original_stationary_motion_on_a_genuine_immersed_physical_section_is_a_local_isometry_of_its_actual_screen_metric_on_one_full_product_germ
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H:ClassificationInput (M:=M) (S:=S)) (Q:E→M) (P:E×ℝ→E) (p:E)
    (qj:∀ᶠ a in 𝓝 p,MDifferentiableAt 𝓘(ℝ,E) STModel Q a) (p0:P (p,0)=p)
    (jets:∀ᶠ a in 𝓝 (p,(0:ℝ)),DifferentiableAt ℝ P a ∧ Q (P a)=H.flow.eval a.2 (Q a.1)):
    ∀ᶠ a in 𝓝 (p,(0:ℝ)),∀u v:E,
      let j:=fun b:E=>P (b,a.2)
      let D:=mfderiv 𝓘(ℝ,E) STModel Q (P a)
      H.g (Q (P a)) (D (fderiv ℝ j a.1 u)) (D (fderiv ℝ j a.1 v))=
      H.g (Q a.1) (mfderiv 𝓘(ℝ,E) STModel Q a.1 u) (mfderiv 𝓘(ℝ,E) STModel Q a.1 v):=by
  have pc:Tendsto P (𝓝 (p,(0:ℝ))) (𝓝 p):=by simpa only [p0] using jets.self_of_nhds.1.continuousAt.tendsto
  have fst:Tendsto (fun a:E×ℝ=>a.1) (𝓝 (p,(0:ℝ))) (𝓝 p):=continuous_fst.tendsto _
  have germs:∀ᶠ a in 𝓝 (p,(0:ℝ)),∀ᶠ w in 𝓝 a,Q (P w)=H.flow.eval w.2 (Q w.1):=eventually_eventually_nhds.mpr (jets.mono (fun _ e=>e.2))
  filter_upwards [pc.eventually qj,fst.eventually qj,jets,germs] with a qa qb aj localEq
  let j:=fun b:E=>P (b,a.2)
  let I:=fun b:E=>(b,a.2)
  have i0:I a.1=a:=rfl
  have dI:DifferentiableAt ℝ I a.1:=differentiableAt_id.prodMk (differentiableAt_const a.2)
  have da:DifferentiableAt ℝ P (I a.1):=by rw [i0];exact aj.1
  have dj:DifferentiableAt ℝ j a.1:=da.comp a.1 dI
  have loc:Q ∘ j=ᶠ[𝓝 a.1] H.flow.eval a.2 ∘ Q:=by
    have it:Tendsto I (𝓝 a.1) (𝓝 a):=i0 ▸ dI.continuousAt.tendsto
    exact it.eventually localEq
  have qj':MDifferentiableAt 𝓘(ℝ,E) STModel Q (j a.1):=by change MDifferentiableAt 𝓘(ℝ,E) STModel Q (P (a.1,a.2));exact qa
  exact H.a_label_transition_that_intertwines_two_actual_physical_sections_and_the_original_stationary_motion_preserves_their_true_pulled_back_physical_bilinear_metrics Q Q j a.2 a.1 qb qj' dj loc
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_joint_local_angular_flow_realized_by_the_original_stationary_motion_on_a_genuine_immersed_physical_section_is_a_local_isometry_of_its_actual_screen_metric_on_one_full_product_germ
