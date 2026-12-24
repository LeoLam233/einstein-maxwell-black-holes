import DOC_ACTUAL_PATHCLASS_COVER_SHEET_HOMEOMORPH_R2
import Mathlib.Topology.Sequences

open Set Filter
open scoped Topology
namespace EMClassification

theorem actualPathCover_firstCountable {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [ChartedSpace SpaceTimeModel X] (x0 : X) :
    @FirstCountableTopology (actualPathClassCover x0) (actualPathCoverTopology x0) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  constructor
  intro y
  obtain ⟨W,hW,hy,_⟩ := actualPathCoverSheets_of_neighborhood x0 y univ isOpen_univ (mem_univ _)
  obtain ⟨U,a,rfl⟩ := hW
  let W := actualPathClassSheet x0 U.center.val U.site U.classLeg a
  let z : W := ⟨y,hy⟩
  let e := actualPathCoverSheet_homeomorph x0 U a
  have hO : IsOpen W := (actualPathCoverSheets_basis x0).isOpen ⟨U,a,rfl⟩
  have h₁ : map e.symm (𝓝 (e z)) = 𝓝 z := by
    rw [e.symm.isOpenEmbedding.map_nhds_eq,e.symm_apply_apply]
  have h₂ : map (Subtype.val : W → actualPathClassCover x0) (𝓝 z) = 𝓝 y :=
    hO.isOpenEmbedding_subtypeVal.map_nhds_eq z
  rw [← h₂, ← h₁]
  infer_instance

end EMClassification
#print axioms EMClassification.actualPathCover_firstCountable
