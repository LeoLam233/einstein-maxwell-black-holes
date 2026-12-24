import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR
import TOD6_HORIZON_ACTUAL_SEPARATED_COMPACT_MODEL_BUFFER_LIFT
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X Y₁ Y₂ : Type*} [TopologicalSpace X]
  [MetricSpace Y₁] [ProperSpace Y₁] [MetricSpace Y₂] [ProperSpace Y₂]

theorem original_actual_separated_two_ambient_chart_buffers_one_common_open_window
    (E : Set X)
    (p : X)
    (U : Set X) (hU : IsOpen U) (hpU : p ∈ U)
    (V W : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)))
    (hCover : (OriginalExteriorSideGerm.point (sheets:=originalExteriorSideLabels E)) ⁻¹' U ⊆ V ∪ W)
    (a : OpenPartialHomeomorph X Y₁) (b : OpenPartialHomeomorph X Y₂)
    (Q : Set Y₁) (R : Set Y₂) (hQ : IsClosed Q) (hR : IsClosed R)
    (hpA : p ∈ a.source) (hpB : p ∈ b.source)
    (e : ↥V ≃ₜ ↥(a.target ∩ Q)) (f : ↥W ≃ₜ ↥(b.target ∩ R))
    (hV : ∀ x : V, (e x : Y₁) = a x.val.point)
    (hW : ∀ x : W, (f x : Y₂) = b x.val.point) :
    ∃ U' : Set X, IsOpen U' ∧ p ∈ U' ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)), IsCompact K ∧
        (OriginalExteriorSideGerm.point (sheets:=originalExteriorSideLabels E)) ⁻¹' U' ⊆ K := by
  let π := OriginalExteriorSideGerm.point (sheets:=originalExteriorSideLabels E)
  obtain ⟨A,hA,K,hK,hAK⟩ := original_actual_open_label_has_compact_model_buffer π V a Q hQ e hV hpA
  obtain ⟨B,hB,L,hL,hBL⟩ := original_actual_open_label_has_compact_model_buffer π W b R hR f hW hpB
  obtain ⟨U',hUU',ho,hp⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hpU) (inter_mem hA hB))
  refine ⟨U',ho,hp,K∪L,hK.union hL,?_⟩
  intro z hz
  obtain ⟨hzU,hzA,hzB⟩ := hUU' hz
  rcases hCover hzU with h | h
  · exact Or.inl (hAK ⟨h,hzA⟩)
  · exact Or.inr (hBL ⟨h,hzB⟩)

end
end EMClassification
#print axioms EMClassification.original_actual_separated_two_ambient_chart_buffers_one_common_open_window