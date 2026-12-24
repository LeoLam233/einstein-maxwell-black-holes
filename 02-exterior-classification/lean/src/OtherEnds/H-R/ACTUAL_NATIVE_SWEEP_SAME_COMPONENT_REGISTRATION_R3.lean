import TOD6_OTHER_END_ACTUAL_ORIGINAL_CUT_COMPONENT_PREIMAGE_OPEN_R2
import TOD6_OTHER_END_ACTUAL_WRITTEN_SWEPT_PLANE_JET_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The exact forward written sweep of a native plane stays on the
same physical stationary translates of that plane component. This
is the geometric registration needed by the return-minimum proof. -/
theorem ClassificationInput.other_end_actual_native_plane_sweep_reads_same_cut_component
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ p : H.outside) (hp : p ∈ H.cutComponent x₀)
    (x : SpaceModel) (hx : E.R₀ < ‖x‖) (he : E.ι x = p.val)
    (P : SpaceModel →L[ℝ] ℝ) :
    let e := extChartAt STModel p.val
    let c := fun y : P.ker => e (E.ι (x+y.val))
    let Q := fun z : ℝ × P.ker => H.actualFlowboxWritten p (z.1,c z.2)
    ∀ᶠ z in 𝓝 ((0:ℝ),(0 : P.ker)), ∃ q ∈ H.cutComponent x₀,
      (∃ y : SpaceModel, E.R₀ < ‖y‖ ∧ E.ι y = q.val ∧ P y = P x) ∧
      e.symm (Q z) = H.flow.eval z.1 q.val := by
  let e := extChartAt STModel p.val
  let a := fun y : P.ker => x+y.val
  let c := fun y : P.ker => e (E.ι (a y))
  let Q := fun z : ℝ × P.ker => H.actualFlowboxWritten p (z.1,c z.2)
  have ha₀ : a 0 = x := by simp [a]
  have hA : Continuous a := continuous_const.add P.ker.subtypeL.continuous
  let O := {y : SpaceModel | E.R₀ < ‖y‖ ∧ ∃ q ∈ H.cutComponent x₀, q.val = E.ι y}
  have hO : IsOpen O := H.other_end_original_cut_component_preimage_is_open E x₀
  have hxO : x ∈ O := ⟨hx,p,hp,he.symm⟩
  have hMap : Tendsto (a ∘ Prod.snd : ℝ × P.ker → SpaceModel)
      (𝓝 (0,0)) (𝓝 x) := by
    have h := (hA.comp continuous_snd).continuousAt (x:=((0:ℝ),(0:P.ker))).tendsto
    change Tendsto _ _ (𝓝 (a 0)) at h
    rwa [ha₀] at h
  have hEc : ContinuousAt E.ι x :=
    E.smooth.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
  have hF : Tendsto (E.ι ∘ a ∘ (Prod.snd : ℝ × P.ker → P.ker))
      (𝓝 (0,0)) (𝓝 p.val) := he ▸ hEc.tendsto.comp hMap
  have hΨ : Tendsto (fun z : ℝ × P.ker => H.flow.eval z.1 (E.ι (a z.2)))
      (𝓝 (0,0)) (𝓝 p.val) := by
    have h := H.flow_smooth.continuous.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.prodMk_nhds hF)
    change Tendsto _ _ (𝓝 (H.flow.eval 0 p.val)) at h
    rwa [H.flow.zero] at h
  have hSrc : p.val ∈ e.source := mem_extChartAt_source p.val
  filter_upwards [hMap.eventually_mem (hO.mem_nhds hxO),
    hF.eventually_mem ((isOpen_extChartAt_source p.val).mem_nhds hSrc),
    hΨ.eventually_mem ((isOpen_extChartAt_source p.val).mem_nhds hSrc)] with z hz hCut hFlow
  obtain ⟨hr,q,hq,hqEq⟩ := hz
  refine ⟨q,hq,⟨a z.2,hr,hqEq.symm,?_⟩,?_⟩
  · change P (x+z.2.val) = P x
    rw [map_add,show P z.2.val = 0 from z.2.property,add_zero]
  · change e.symm (e (H.flow.eval z.1 (e.symm (e (E.ι (a z.2)))))) = H.flow.eval z.1 q.val
    change E.ι (a z.2) ∈ e.source at hCut
    change H.flow.eval z.1 (E.ι (a z.2)) ∈ e.source at hFlow
    rw [e.left_inv hCut,e.left_inv hFlow]
    exact congrArg (H.flow.eval z.1) hqEq.symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_plane_sweep_reads_same_cut_component