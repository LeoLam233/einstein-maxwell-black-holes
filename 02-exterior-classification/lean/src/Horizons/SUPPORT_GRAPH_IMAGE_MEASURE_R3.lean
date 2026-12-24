import TOD6_HORIZON_UPPER_SUPPORT_TEST_SUPPORT_R2

open Set Function MeasureTheory
namespace EMClassification

theorem horizon_support_graph_image_measurable
    (e : OpenPartialHomeomorph SpaceModel SpaceModel) (P : SpaceModel → SpaceTimeModel)
    (he : (e : SpaceModel → SpaceModel) = nullAreaGraphProjection ∘ P)
    {D : Set SpaceModel} (hD : MeasurableSet D) (hDS : D ⊆ e.source) :
    MeasurableSet ((nullAreaGraphProjection ∘ P) '' D) := by
  rw [← he]
  have hEq : e '' D = e.target ∩ e.symm ⁻¹' D := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e.map_source (hDS hy), by simpa only [mem_preimage,e.left_inv (hDS hy)] using hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨e.symm x,hy,e.right_inv hx⟩
  rw [hEq,inter_comm]
  let g : e.target → SpaceModel := fun x => e.symm x
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm
  have hSet : MeasurableSet (g ⁻¹' D) := hg.measurable hD
  have hEmb : MeasurableEmbedding (Subtype.val : e.target → SpaceModel) :=
    MeasurableEmbedding.subtype_coe e.open_target.measurableSet
  have hImg : (Subtype.val : e.target → SpaceModel) '' (g ⁻¹' D) =
      e.symm ⁻¹' D ∩ e.target := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · rintro ⟨hx,ht⟩
      exact ⟨⟨x,ht⟩,hx,rfl⟩
  rw [← hImg]
  exact hEmb.measurableSet_image' hSet

end EMClassification
#print axioms EMClassification.horizon_support_graph_image_measurable