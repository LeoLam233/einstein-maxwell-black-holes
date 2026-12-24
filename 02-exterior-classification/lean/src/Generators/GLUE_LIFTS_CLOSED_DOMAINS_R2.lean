import TOD6_HORIZON_GENERATOR_GLUE_COMPATIBLE_LIFTS_R2

open Set Filter Function
open scoped Topology
namespace EMClassification

theorem horizon_generator_glue_lifts_closed_domains
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S T : Set X} (hS : IsClosed S) (hT : IsClosed T)
    (f g : X → Y) (hf : ContinuousOn f S) (hg : ContinuousOn g T)
    (hEq : EqOn f g (S ∩ T)) :
    ∃ F : X → Y, ContinuousOn F (S ∪ T) ∧ EqOn F f S ∧ EqOn F g T := by
  classical
  let F := S.piecewise f g
  have heS : EqOn F f S := fun t ht => piecewise_eq_of_mem S f g ht
  have heT : EqOn F g T := by
    intro t ht
    by_cases hs : t ∈ S
    · exact (heS hs).trans (hEq ⟨hs,ht⟩)
    · exact piecewise_eq_of_notMem S f g hs
  refine ⟨F,?_,heS,heT⟩
  intro t _
  change Tendsto F (𝓝[S ∪ T] t) (𝓝 (F t))
  rw [nhdsWithin_union]
  apply tendsto_sup.mpr
  have hOne (U : Set X) (hU : IsClosed U) (v : X → Y)
      (hv : ContinuousOn v U) (h : EqOn F v U) :
      Tendsto F (𝓝[U] t) (𝓝 (F t)) := by
    by_cases ht : t ∈ U
    · rw [h ht]
      exact (hv t ht).congr' (mem_of_superset (self_mem_nhdsWithin : U ∈ 𝓝[U] t)
        (fun x hx => (h hx).symm))
    · have hn : ¬ (𝓝[U] t).NeBot := fun h' => ht (hU.closure_eq ▸
        (mem_closure_iff_nhdsWithin_neBot.mpr h'))
      rw [not_neBot.mp hn]
      exact tendsto_bot
  exact ⟨hOne S hS f hf heS,hOne T hT g hg heT⟩

end EMClassification
#print axioms EMClassification.horizon_generator_glue_lifts_closed_domains