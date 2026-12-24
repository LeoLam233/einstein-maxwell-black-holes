import TOD2_REALIZATION_ACTUAL_CUT_HALFSPACE_PRODUCT_MODEL_R2
import TOD2_REALIZATION_ACTUAL_GLUE_PUBLISHED_INCLUSIONS_TRUE_DIFFERENTIAL

/-! Assemble a boundary charted space from actual local charts.
The atlas records the specified literal relative neighborhoods. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 970000
variable {X Y H K:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H] [TopologicalSpace K]

theorem original_actual_charted_space_from_a_chart_in_each_real_point
    (C:∀x:X,∃e:OpenPartialHomeomorph X H,x∈e.source) :
    Nonempty (ChartedSpace H X) := by
  choose A hA using C
  refine ⟨{ atlas:=range A
            chartAt:=A
            mem_chart_source:=hA
            chart_mem_atlas:=mem_range_self }⟩

@[instance_reducible] def original_actual_chart_change_model [ChartedSpace H X] (L:H≃ₜK) : ChartedSpace K X where
  atlas:=(fun e:OpenPartialHomeomorph X H=>e.trans L.toOpenPartialHomeomorph) '' atlas H X
  chartAt x:=(chartAt H x).trans L.toOpenPartialHomeomorph
  mem_chart_source x:=by
    exact ⟨mem_chart_source H x,mem_univ _⟩
  chart_mem_atlas x:=mem_image_of_mem _ (chart_mem_atlas H x)

theorem original_actual_chart_from_physical_open_embedding
    [ChartedSpace H X] (f:X→Y) (F:IsOpenEmbedding f) (x:X) (L:H≃ₜK) :
    ∃e:OpenPartialHomeomorph Y K,f x∈e.source := by
  let _ : Nonempty X:=⟨x⟩
  let e:OpenPartialHomeomorph Y H:=installedOpenChart (E:=H) f F x
  have M : f x∈e.source:=by
    change f x∈((F.toOpenPartialHomeomorph f).symm.trans (chartAt H x)).source
    refine ⟨?_,?_⟩
    · rw [OpenPartialHomeomorph.symm_symm]
      exact (F.toOpenPartialHomeomorph f).map_source (mem_univ x)
    · change (F.toOpenPartialHomeomorph f).symm (f x)∈(chartAt H x).source
      have R : (F.toOpenPartialHomeomorph f).symm (f x)=x:=(F.toOpenPartialHomeomorph f).left_inv (mem_univ x)
      rw [R]
      exact mem_chart_source H x
  exact ⟨e.trans L.toOpenPartialHomeomorph,⟨M,mem_univ _⟩⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_charted_space_from_a_chart_in_each_real_point
#print axioms EMClassification.ConverseGlue.original_actual_chart_change_model
#print axioms EMClassification.ConverseGlue.original_actual_chart_from_physical_open_embedding
