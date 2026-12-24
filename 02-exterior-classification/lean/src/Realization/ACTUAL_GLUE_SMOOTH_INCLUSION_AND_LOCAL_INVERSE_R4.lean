import TOD2_REALIZATION_ACTUAL_GLUE_MANIFOLD_FROM_SAME_OVERLAPS_R3

/-! The actual installed chart has exactly the old local coordinates.
In particular the native open inclusions and their real local
inverses are smooth for the actual constructed atlas, not fields
attached to an abstract gluing certificate. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {Y Z E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z]
  [IsManifold (modelWithCornersSelf ℝ E) ∞ Y]
  [IsManifold (modelWithCornersSelf ℝ E) ∞ Z]

theorem original_installed_actual_smooth_inclusion_and_local_inverse
    (f:Y→Z) (hf:IsOpenEmbedding f) (x:Y)
    (ad:installedOpenChart (E:=E) f hf x∈atlas E Z) :
    let a:=chartAt E x
    let b:=installedOpenChart (E:=E) f hf x
    let R:=a.symm∘b
    ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞ f x∧
    ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞ R (f x)∧
    R (f x)=x∧
    (R∘f) =ᶠ[𝓝 x] id ∧ (f∘R) =ᶠ[𝓝 (f x)] id := by
  intro a b R
  let I:=modelWithCornersSelf ℝ E
  have ax:x∈a.source := mem_chart_source E x
  have read (y:Y) (hy:y∈a.source) : f y∈b.source∧b (f y)=a y :=
    installedOpenChart_at_embed (E:=E) f hf x y hy
  obtain ⟨bx,B⟩:=read x ax
  have bc:b∈IsManifold.maximalAtlas I ∞ Z := IsManifold.subset_maximalAtlas ad
  have ac:a∈IsManifold.maximalAtlas I ∞ Y := IsManifold.chart_mem_maximalAtlas x
  have Bx : a x∈b.target := B ▸ b.map_source bx
  have Ax : b (f x)∈a.target := B.symm ▸ a.map_source ax
  have fwd (y:Y) (hy:y∈a.source) : b.symm (a y)=f y := by
    have R:=read y hy
    rw [←R.2]
    exact b.left_inv R.1
  have inv (y:Z) (hy:y∈b.source) : f (R y)=y := by
    obtain ⟨q,hq,Q,BQ⟩:=installed_open_chart_source_has_same_local_origin (E:=E) f hf x y hy
    change f (a.symm (b y))=y
    rw [BQ,a.left_inv hq]
    exact Q
  have f0 : ContMDiffAt I I ∞ f x := by
    have G := (contMDiffAt_symm_of_mem_maximalAtlas bc Bx).comp x
      (contMDiffAt_of_mem_maximalAtlas ac ax)
    apply G.congr_of_eventuallyEq
    filter_upwards [a.open_source.mem_nhds ax] with y hy
    simpa only [Function.comp_apply] using (fwd y hy).symm
  have i0 : ContMDiffAt I I ∞ R (f x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas ac Ax).comp _ (contMDiffAt_of_mem_maximalAtlas bc bx)
  refine ⟨f0,i0,?_,?_,?_⟩
  · change a.symm (b (f x))=x
    rw [B,a.left_inv ax]
  · filter_upwards [a.open_source.mem_nhds ax] with y hy
    change a.symm (b (f y))=y
    rw [(read y hy).2,a.left_inv hy]
  · filter_upwards [b.open_source.mem_nhds bx] with y hy
    exact inv y hy

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_installed_actual_smooth_inclusion_and_local_inverse
