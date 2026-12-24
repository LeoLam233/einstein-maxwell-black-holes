import TOD6_HORIZON_UPPER_GRAPH_PARAMETER_RECTANGLE_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_support_projection_contains_base_germ
    (P : SpaceModel → SpaceTimeModel) (e : OpenPartialHomeomorph SpaceModel SpaceModel)
    (he : (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ P)
    (he₀ : (0 : SpaceModel) ∈ e.source) (hz : e 0 = 0) {s : ℝ} (hs : 0 < s) :
    (nullAreaGraphProjection ∘ P) ''
        (rayParameterFrame.symm ⁻¹' (Icc (-s) s ×ˢ closedBall (0 : LabelPlane) s)) ∈
      𝓝 (0 : SpaceModel) := by
  let B := rayParameterFrame.symm ⁻¹' (Ioo (-s) s ×ˢ ball (0 : LabelPlane) s)
  have hB : IsOpen B := (isOpen_Ioo.prod isOpen_ball).preimage rayParameterFrame.symm.continuous
  have hB₀ : (0 : SpaceModel) ∈ B := by
    change rayParameterFrame.symm 0 ∈ Ioo (-s) s ×ˢ ball (0 : LabelPlane) s
    rw [map_zero]
    exact ⟨⟨neg_lt_zero.mpr hs,hs⟩,mem_ball_self hs⟩
  have hImg : IsOpen (e '' (e.source ∩ B)) := e.isOpen_image_of_subset_source
    (e.open_source.inter hB) inter_subset_left
  have hm : (0 : SpaceModel) ∈ e '' (e.source ∩ B) := ⟨0,⟨he₀,hB₀⟩,hz⟩
  rw [← he]
  exact mem_of_superset (hImg.mem_nhds hm)
    (image_mono (fun _ h => ⟨⟨h.2.1.1.le,h.2.1.2.le⟩,ball_subset_closedBall h.2.2⟩))

end
end EMClassification
#print axioms EMClassification.horizon_support_projection_contains_base_germ