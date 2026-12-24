import NULL_AREA_ACTUAL_GRAPH_CHART

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The actual graph box image of any open product subbox is open
in the original ambient spacetime. This provides the open sets
used for compactly supported localization. -/
theorem nullArea_actualGraphBox_isOpen_image
    (p : M) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (z₀ : SpaceTimeModel) (η : ℝ) (hη : η^2 = 1)
    {U : Set (ℝ × SpaceModel)} (hU : IsOpen U)
    (hmap : MapsTo (fun b => z₀ + L.symm (fluxBoxFrame η hη b)) U
      (extChartAt STModel p).target) :
    IsOpen ((chronologyActualFramePoint p L z₀ ∘ fluxBoxFrame η hη) '' U) := by
  let e := extChartAt STModel p
  let F := fun b : ℝ × SpaceModel => z₀+L.symm (fluxBoxFrame η hη b)
  have hFopen : IsOpenMap F :=
    (Homeomorph.addLeft z₀).isOpenMap.comp (L.symm.isOpenMap.comp (fluxBoxFrame η hη).isOpenMap)
  have htarget : F '' U ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact hmap hx
  have he : e.symm '' (F '' U) = e.source ∩ e ⁻¹' (F '' U) := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨e.map_target (htarget hz),?_⟩
      change e (e.symm z) ∈ F '' U
      rwa [e.right_inv (htarget hz)]
    · rintro ⟨hq,hFq⟩
      exact ⟨e q,hFq,e.left_inv hq⟩
  have ho : IsOpen (e.source ∩ e ⁻¹' (F '' U)) :=
    (continuousOn_extChartAt p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) (hFopen _ hU)
  rw [← he,image_image] at ho
  exact ho

/-- The original frontier point is the centre of the same physical
graph box, so local compact cutoffs can be chosen on its open image. -/
theorem nullArea_actualGraphBox_center
    (p : M) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (η : ℝ) (hη : η^2 = 1) :
    (chronologyActualFramePoint p L (extChartAt STModel p p) ∘ fluxBoxFrame η hη) (0,0) = p := by
  change (extChartAt STModel p).symm
    (extChartAt STModel p p+L.symm (fluxBoxFrame η hη 0)) = p
  rw [map_zero,map_zero,add_zero,(extChartAt STModel p).left_inv (mem_extChartAt_source p)]

end
end EMClassification
#print axioms EMClassification.nullArea_actualGraphBox_isOpen_image
#print axioms EMClassification.nullArea_actualGraphBox_center
