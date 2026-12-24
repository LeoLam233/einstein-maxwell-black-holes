import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_SURJECTIVE_TWO_FIBER
import TOD6_HORIZON_ACTUAL_SEPARATED_PROJECTION_COMPACT_FROM_FINITELY_LABELLED_BUFFERS_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_COMPACT_MODEL_BUFFER_LIFT
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem original_actual_separated_projection_proper_from_physical_compact_buffers
    (E : Set X)
    (h : ∀ p ∈ closure E, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)), IsCompact K ∧
        OriginalExteriorSideGerm.point ⁻¹' U ⊆ K)
    (C : Set ↥(closure E)) (hC : IsCompact C) :
    IsCompact (originalActualExteriorSeparatedProjection E ⁻¹' C) := by
  classical
  let π : OriginalExteriorSideGerm (originalExteriorSideLabels E) → X :=
    OriginalExteriorSideGerm.point
  have all (p : X) : ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)), IsCompact K ∧ π ⁻¹' U ⊆ K := by
    by_cases hp : p ∈ closure E
    · exact h p hp
    · refine ⟨(closure E)ᶜ,isClosed_closure.isOpen_compl,hp,∅,isCompact_empty,?_⟩
      intro l hl
      exact (hl (original_actual_side_germ_base_point_in_exterior_closure E l)).elim
  choose U hU hpU K hK hSub using all
  have hCompact : IsCompact (π ⁻¹' (Subtype.val '' C)) :=
    original_separated_projection_compact_preimage_from_label_buffers π
      OriginalExteriorSideGerm.point_continuous U hU hpU K hK hSub _ (hC.image continuous_subtype_val)
  have hEq : (originalActualExteriorSeparatedProjection E) ⁻¹' C = π ⁻¹' (Subtype.val '' C) := by
    ext l
    constructor
    · intro hl
      exact ⟨originalActualExteriorSeparatedProjection E l,hl,rfl⟩
    · rintro ⟨p,hp,he⟩
      change originalActualExteriorSeparatedProjection E l ∈ C
      exact Eq.mp (congrArg (fun q : ↥(closure E) => q ∈ C)
        (Subtype.ext he : p = originalActualExteriorSeparatedProjection E l)) hp
  rwa [hEq]

end
end EMClassification
#print axioms EMClassification.original_actual_separated_projection_proper_from_physical_compact_buffers