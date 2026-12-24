import DOC_ACTUAL_PATHCLASS_COVER_SHEET_HOMEOMORPH_R2
import Mathlib.Topology.Covering.Basic

open Set Function
open scoped Topology

namespace EMClassification

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpaceTimeModel X]

/-- The original based path-class construction really is a covering.
Its trivializations are made from the actual simply connected chart
pieces and genuinely disjoint sheets, with the original endpoint map. -/
theorem actualPathCoverProjection_isCoveringMap
    [PathConnectedSpace X] (x₀ : X) :
    let _ : TopologicalSpace (actualPathClassCover x₀) := actualPathCoverTopology x₀
    IsCoveringMap (actualPathClassProjection x₀) := by
  let _ : TopologicalSpace (actualPathClassCover x₀) := actualPathCoverTopology x₀
  let π := actualPathClassProjection x₀
  change IsCoveringMap π
  intro x
  obtain ⟨U,hUcenter,_⟩ := actualPathCoverChart_contains_small_center x univ isOpen_univ (mem_univ _)
  have hx : x ∈ U.site := hUcenter ▸ U.center.property
  let I := Path.Homotopic.Quotient x₀ U.center.val
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  let _ : Nonempty I :=
    ⟨Path.Homotopic.Quotient.mk ((PathConnectedSpace.joined x₀ U.center.val).somePath)⟩
  let _ : Nonempty (X → actualPathClassCover x₀) :=
    ⟨fun _ => ⟨x₀,Path.Homotopic.Quotient.refl x₀⟩⟩
  let S (a : I) := actualPathClassSheet x₀ U.center.val U.site U.classLeg a
  have hSO (a : I) : IsOpen (S a) := (actualPathCoverSheets_basis x₀).isOpen ⟨U,a,rfl⟩
  have hImg (a : I) : π '' S a = U.site :=
    actualPathClassSheet_projection_image x₀ U.center.val U.site U.classLeg a
  have hOpen (a : I) {W : Set X} (hW : W ⊆ U.site) :
      IsOpen W ↔ IsOpen (π ⁻¹' W ∩ S a) := by
    constructor
    · intro ho
      exact (ho.preimage (actualPathCoverProjection_continuous x₀)).inter (hSO a)
    · intro ho
      have him : π '' (π ⁻¹' W ∩ S a) = W := by
        apply Set.Subset.antisymm
        · rintro _ ⟨y,hy,rfl⟩
          exact hy.1
        · intro z hz
          have hh : z ∈ π '' S a := by rw [hImg]; exact hW hz
          obtain ⟨y,hy,hyz⟩ := hh
          exact ⟨y,⟨by change π y ∈ W; rwa [hyz],hy⟩,hyz⟩
      rw [← him]
      exact (actualPathCoverProjection_open x₀) _ ho
  have hInj (a : I) : (S a).InjOn π := by
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩ he
    have hzw : z=w := Subtype.ext he
    subst w
    rfl
  have hSurj (a : I) : (S a).SurjOn π U.site := by
    intro y hy
    simpa only [hImg] using hy
  have hdis : Pairwise (Disjoint on S) := fun a b h =>
    actualPathClassSheet_disjoint x₀ U.center.val U.site U.classLeg h
  have hcov : π ⁻¹' U.site ⊆ ⋃ a, S a :=
    (actualPathClassSheet_cover x₀ U.center.val U.site U.classLeg).subset
  let tr := IsOpen.trivializationDiscrete (f:=π) S U.site U.isOpen_site hOpen hInj hSurj hdis hcov
  have hxt : x ∈ tr.baseSet := by simpa [tr] using hx
  exact (IsEvenlyCovered.of_trivialization hxt).to_isEvenlyCovered_preimage

end EMClassification

#print axioms EMClassification.actualPathCoverProjection_isCoveringMap
