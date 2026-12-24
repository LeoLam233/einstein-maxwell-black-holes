import TOD6_OTHER_END_ACTUAL_EACH_SELECTED_ACTUAL_BIFURCATING_EDGE_HAS_AN_ANGULAR_KILLING_FLOW_THAT_PRESERVES_ITS_OWN_SMOOTH_METRIC_IN_BOTH_SLOTS_ON_A_FULL_TRUE_GERM_OF_LABELS_AND_STATIONARY_TIMES_R4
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

theorem the_zero_time_angular_metric_of_a_real_sheet_is_exactly_the_metric_of_the_genuine_joint_lip_immersion_to_which_its_zero_section_agrees_as_an_event_germ
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (H:ClassificationInput (M:=M) (S:=S)) (F:V×ℝ→M) (J:V→M) (p:V)
    (event:∀ᶠ y in 𝓝 p,F (y,0)=J y)
    (reg:∀ᶠ a in 𝓝 (p,(0:ℝ)),MDifferentiableAt 𝓘(ℝ,V×ℝ) STModel F a):
    ∀ᶠ y in 𝓝 p,∀u v:V,
      H.g (F (y,0)) (mfderiv 𝓘(ℝ,V×ℝ) STModel F (y,0) (u,0)) (mfderiv 𝓘(ℝ,V×ℝ) STModel F (y,0) (v,0))=
        H.g (J y) (mfderiv 𝓘(ℝ,V) STModel J y u) (mfderiv 𝓘(ℝ,V) STModel J y v):=by
  let I:=𝓘(ℝ,V)
  let K:=𝓘(ℝ,V×ℝ)
  let l:=fun y:V=>(y,(0:ℝ))
  have t:Tendsto l (𝓝 p) (𝓝 (p,(0:ℝ))):=tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [eventually_eventually_nhds.mpr event,t.eventually reg] with y germ fd
  have eq:(F ∘ l)=ᶠ[𝓝 y] J:=germ
  have j:HasFDerivAt l (ContinuousLinearMap.inl ℝ V ℝ) y:=(ContinuousLinearMap.inl ℝ V ℝ).hasFDerivAt
  have sm:MDifferentiableAt I K l y:=mdifferentiableAt_iff_differentiableAt.mpr j.differentiableAt
  have col(u:V):mfderiv K STModel F (y,0) (u,0)=mfderiv I STModel J y u:=by
    have ew:=eq.mfderiv_eq (I:=I) (I':=STModel)
    have row:=congrArg (fun L:V→L[ℝ]SpaceTimeModel=>L u) ew
    change mfderiv I STModel (F ∘ l) y u=mfderiv I STModel J y u at row
    rw [mfderiv_comp y fd sm,mfderiv_eq_fderiv,j.fderiv] at row
    exact row
  have atY:F (y,0)=J y:=germ.self_of_nhds
  intro u v
  rw [col u,col v,atY]
end
end EMClassification
#print axioms EMClassification.the_zero_time_angular_metric_of_a_real_sheet_is_exactly_the_metric_of_the_genuine_joint_lip_immersion_to_which_its_zero_section_agrees_as_an_event_germ
