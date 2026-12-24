import DOC_ACTUAL_PATHCLASS_COVER_CHARTS_R2
import Mathlib.Topology.Constructions
import Mathlib.Topology.IsLocalHomeomorph

open Set

namespace EMClassification

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpaceTimeModel X]

/-- Each genuine sheet is homeomorphic to the very same actual base chart
site by the actual endpoint projection. -/
noncomputable def actualPathCoverSheet_homeomorph
    (x₀ : X) (U : ActualPathCoverChart X) (a : Path.Homotopic.Quotient x₀ U.center.val) :
    let _ : TopologicalSpace (actualPathClassCover x₀) := actualPathCoverTopology x₀
    (actualPathClassSheet x₀ U.center.val U.site U.classLeg a) ≃ₜ U.site := by
  let _ : TopologicalSpace (actualPathClassCover x₀) := actualPathCoverTopology x₀
  let W := actualPathClassSheet x₀ U.center.val U.site U.classLeg a
  let π := actualPathClassProjection x₀
  have hProj : π '' W = U.site :=
    actualPathClassSheet_projection_image x₀ U.center.val U.site U.classLeg a
  let f : W ≃ U.site :=
    { toFun := fun y => ⟨π y.val, hProj ▸ mem_image_of_mem π y.property⟩
      invFun := fun y => ⟨⟨y.val,a.trans (U.classLeg y)⟩, ⟨y,rfl⟩⟩
      left_inv := by
        rintro ⟨y,⟨z,rfl⟩⟩
        rfl
      right_inv := by intro y; rfl }
  have hW : IsOpen W := (actualPathCoverSheets_basis x₀).isOpen ⟨U,a,rfl⟩
  have hCont : Continuous f := by
    apply Continuous.subtype_mk
    exact (actualPathCoverProjection_continuous x₀).comp continuous_subtype_val
  have hOpen : IsOpenMap f := by
    intro P hP
    let Q : Set X := π '' ((Subtype.val : W → actualPathClassCover x₀) '' P)
    have hQ : IsOpen Q :=
      (actualPathCoverProjection_open x₀) _ (hW.isOpenEmbedding_subtypeVal.isOpenMap P hP)
    have heq : f '' P = (Subtype.val : U.site → X) ⁻¹' Q := by
      apply Set.ext
      intro z
      constructor
      · rintro ⟨y,hy,hz⟩
        exact ⟨y.val,⟨y,hy,rfl⟩,congrArg Subtype.val hz⟩
      · rintro ⟨_,⟨y,hy,rfl⟩,hz⟩
        exact ⟨y,hy,Subtype.ext hz⟩
    rw [heq]
    exact hQ.preimage continuous_subtype_val
  exact f.toHomeomorphOfContinuousOpen hCont hOpen

theorem actualPathCoverProjection_isLocalHomeomorph
    (x₀ : X) :
    let _ : TopologicalSpace (actualPathClassCover x₀) := actualPathCoverTopology x₀
    IsLocalHomeomorph (actualPathClassProjection x₀) := by
  let _ : TopologicalSpace (actualPathClassCover x₀) := actualPathCoverTopology x₀
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro p
  obtain ⟨W,hW,hp,_⟩ := actualPathCoverSheets_of_neighborhood x₀ p univ isOpen_univ (mem_univ _)
  obtain ⟨U,a,rfl⟩ := hW
  have hOp : IsOpen (actualPathClassSheet x₀ U.center.val U.site U.classLeg a) :=
    (actualPathCoverSheets_basis x₀).isOpen ⟨U,a,rfl⟩
  refine ⟨_,hOp.mem_nhds hp,?_⟩
  exact U.isOpen_site.isOpenEmbedding_subtypeVal.comp
    (actualPathCoverSheet_homeomorph x₀ U a).isOpenEmbedding

omit [ChartedSpace SpaceTimeModel X] in
theorem actualPathCoverProjection_surjective (x₀ : X) [PathConnectedSpace X] :
    Function.Surjective (actualPathClassProjection x₀) := by
  intro x
  exact ⟨⟨x,Path.Homotopic.Quotient.mk ((PathConnectedSpace.joined x₀ x).somePath)⟩,rfl⟩

end EMClassification

#print axioms EMClassification.actualPathCoverSheet_homeomorph
#print axioms EMClassification.actualPathCoverProjection_isLocalHomeomorph
#print axioms EMClassification.actualPathCoverProjection_surjective
