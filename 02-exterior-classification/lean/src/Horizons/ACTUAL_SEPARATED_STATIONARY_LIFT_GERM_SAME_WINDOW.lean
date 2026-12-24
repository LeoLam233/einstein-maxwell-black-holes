import TOD6_HORIZON_ACTUAL_SEPARATED_STATIONARY_COMMON_TIME_BOX_LABEL
import TOD6_HORIZON_ACTUAL_SEPARATED_HOMEOMORPH_LIFT_ACTION_R2
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem original_actual_side_germ_contains_each_ambient_neighborhood
    {sheets : X → Set (Set X)} (l : OriginalExteriorSideGerm sheets)
    (U : Set X) (hU : U ∈ 𝓝 l.point) :
    U ∈ l.germ := by
  obtain ⟨V,_,_,hG⟩ := l.actual
  rw [hG]
  exact nhdsWithin_le_nhds hU

theorem original_actual_lift_preserves_label_in_common_small_window
    (E U V : Set X) (hU : IsOpen U)
    (f : X ≃ₜ X) (hE : f '' E = E) (hMap : MapsTo f (V∩U) V)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels E))
    (hl : l.point ∈ U) (hV : V ∈ l.germ) :
    V ∈ (originalActualExteriorLiftHomeomorph E f hE l).germ := by
  change f ⁻¹' V ∈ l.germ
  have hSub : V∩U ⊆ f ⁻¹' V := hMap
  exact Filter.mem_of_superset
    (inter_mem hV (original_actual_side_germ_contains_each_ambient_neighborhood l U (hU.mem_nhds hl)))
    hSub

end
end EMClassification
#print axioms EMClassification.original_actual_side_germ_contains_each_ambient_neighborhood
#print axioms EMClassification.original_actual_lift_preserves_label_in_common_small_window