import TOD2_REALIZATION_ACTUAL_GLUE_PUBLISHED_INCLUSIONS_TRUE_DIFFERENTIAL
import TOD2_REALIZATION_ORIGINAL_GLUE_COMPLETE_STATIONARY_ACTION_R2

/-! The original complete stationary action on the actual open
glue is jointly smooth, by its same genuine local inverse and
the original native time translation on every patch. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E Y Z:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z]
  [IsManifold (modelWithCornersSelf ℝ E) ∞ Y] [IsManifold (modelWithCornersSelf ℝ E) ∞ Z]

theorem original_glued_flow_jointly_smooth_through_one_actual_installed_chart
    (ι:Y→Z) (h:IsOpenEmbedding ι) (Ft:ℝ→Y→Y) (f:ℝ→Z→Z)
    (F:ContMDiff (RModel.prod (modelWithCornersSelf ℝ E)) (modelWithCornersSelf ℝ E) ∞
      (fun a:ℝ×Y=>Ft a.1 a.2))
    (A:∀y,installedOpenChart (E:=E) ι h y∈atlas E Z)
    (read:∀t y,f t (ι y)=ι (Ft t y))
    (s:ℝ) (x:Y) :
    ContMDiffAt (RModel.prod (modelWithCornersSelf ℝ E)) (modelWithCornersSelf ℝ E) ∞
      (fun a:ℝ×Z=>f a.1 a.2) (s,ι x) := by
  let I:=modelWithCornersSelf ℝ E
  let R:Z→Y:=(chartAt E x).symm∘installedOpenChart (E:=E) ι h x
  obtain ⟨_,RC,RX,_,RI⟩:=original_installed_actual_smooth_inclusion_and_local_inverse ι h x (A x)
  let Ψ:=fun z:ℝ×Z=>(z.1,R z.2)
  have R₀ : ContMDiffAt I I ∞ R (ι x):=RC
  have L₀ : ContMDiffAt (RModel.prod I) RModel ∞ (Prod.fst:ℝ×Z→ℝ) (s,ι x):=
    contMDiff_fst.contMDiffAt
  have L₁ : ContMDiffAt (RModel.prod I) I ∞ (Prod.snd:ℝ×Z→Z) (s,ι x):=
    contMDiff_snd.contMDiffAt
  have R₁ : ContMDiffAt (RModel.prod I) I ∞ (R∘(Prod.snd:ℝ×Z→Z)) (s,ι x) :=
    R₀.comp (s,ι x) L₁
  have B : ContMDiffAt (RModel.prod I) (RModel.prod I) ∞ Ψ (s,ι x) := L₀.prodMk R₁
  let H:=fun a:ℝ×Y=>Ft a.1 a.2
  have Fn : ContMDiffAt (RModel.prod I) I ∞ (H∘Ψ) (s,ι x) := F.contMDiffAt.comp _ B
  have J : ContMDiffAt I I ∞ ι ((H∘Ψ) (s,ι x)) :=
    (original_installed_actual_smooth_inclusion_and_local_inverse ι h _ (A _)).1
  apply (J.comp _ Fn).congr_of_eventuallyEq
  have ne : Tendsto (Prod.snd:ℝ×Z→Z) (𝓝 (s,ι x)) (𝓝 (ι x)):=continuous_snd.continuousAt
  filter_upwards [ne.eventually RI] with a Pa
  change f a.1 a.2=ι (Ft a.1 (R a.2))
  change ι (R a.2)=a.2 at Pa
  exact (congrArg (f a.1) Pa.symm).trans (read a.1 (R a.2))

variable {K X I:Type*} {C:I→Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace X] [ChartedSpace K X] [∀i,TopologicalSpace (C i)] [∀i,ChartedSpace K (C i)]
  [IsManifold (modelWithCornersSelf ℝ K) ∞ X] [∀i,IsManifold (modelWithCornersSelf ℝ K) ∞ (C i)]

theorem original_glued_model_action_jointly_smooth_in_same_published_atlas
    (e:∀i,OpenPartialHomeomorph (C i) X) (L:K≃L[ℝ]SpaceTimeModel)
    (smooth:let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
      IsManifold (modelWithCornersSelf ℝ K) ∞ (Space e))
    (f:ℝ→X→X) (g:∀i,ℝ→C i→C i)
    (overlap:∀i t c,c∈(e i).source→(e i) (g i t c)=f t (e i c))
    (keep:∀i t c,c∈(e i).source→g i t c∈(e i).source) :
    let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace SpaceTimeModel X:=actualLinearReceivingChartedSpace L
    let _ : ∀i,ChartedSpace SpaceTimeModel (C i):=fun _=>actualLinearReceivingChartedSpace L
    let _ : ChartedSpace SpaceTimeModel (Space e):=actualLinearReceivingChartedSpace L
    ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×X=>f z.1 z.2) →
    (∀i,ContMDiff (RModel.prod STModel) STModel ∞ (fun z:ℝ×C i=>g i z.1 z.2)) →
    ContMDiff (RModel.prod STModel) STModel ∞
      (fun z:ℝ×Space e=>gluedStationaryEval e f g z.1 z.2) := by
  let _ : ChartedSpace K (Space e):=originalGluedChartedSpace e
  let _ : IsManifold (modelWithCornersSelf ℝ K) ∞ (Space e):=smooth
  let _ : ChartedSpace SpaceTimeModel X:=actualLinearReceivingChartedSpace L
  let _ : ∀i,ChartedSpace SpaceTimeModel (C i):=fun _=>actualLinearReceivingChartedSpace L
  let _ : ChartedSpace SpaceTimeModel (Space e):=actualLinearReceivingChartedSpace L
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition L
  let _ : ∀i,IsManifold STModel ∞ (C i):=fun _=>actual_linear_receiving_atlas_has_same_smooth_transition L
  let _ : IsManifold STModel ∞ (Space e):=actual_linear_receiving_atlas_has_same_smooth_transition L
  change _→_→_
  intro F G x
  rcases x with ⟨t,x|⟨i,⟨c,hc⟩⟩⟩
  · change ContMDiffAt (RModel.prod STModel) STModel ∞
      (fun z:ℝ×Space e=>gluedStationaryEval e f g z.1 z.2) (t,exteriorIncl e x)
    let h:=original_exterior_openEmbedding e
    exact original_glued_flow_jointly_smooth_through_one_actual_installed_chart
      (exteriorIncl e) h f (gluedStationaryEval e f g) F
      (fun y=>original_installed_open_chart_keeps_exact_linear_receiving_member L _ h y (Or.inl ⟨y,rfl⟩))
      (fun _ _=>rfl) t x
  · have T := original_glued_flow_jointly_smooth_through_one_actual_installed_chart
      (collarIncl e i) (original_collar_openEmbedding e i) (g i) (gluedStationaryEval e f g) (G i)
      (fun y=>original_installed_open_chart_keeps_exact_linear_receiving_member L _ _ y (Or.inr ⟨⟨i,y⟩,rfl⟩))
      (fun t c=>original_glued_stationary_flow_reads_collar e f g overlap keep i t c) t c
    rwa [collarIncl_beyond e i c hc] at T

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_glued_flow_jointly_smooth_through_one_actual_installed_chart
#print axioms EMClassification.ConverseGlue.original_glued_model_action_jointly_smooth_in_same_published_atlas
