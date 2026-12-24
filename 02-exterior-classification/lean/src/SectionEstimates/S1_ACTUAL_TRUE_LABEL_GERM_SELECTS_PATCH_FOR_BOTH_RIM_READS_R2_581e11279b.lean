import TOD4_TOD5_S1_ACTUAL_BOTH_ORDINARY_RIM_CONTACTS_PRESERVE_THE_SAME_OLD_CUT_SIDE_GERM
import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1200000 in
/-- Away from the actual old-cut closure, any one chosen original
exterior label has a connected neighbourhood germ in the true
open exterior disjoint from that cut. Both vertical germs can
then be read there without identifying a second label. -/
theorem ClassificationInput.actualS1_same_original_label_germ_supplies_connected_cut_free_exterior_room
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (Z : l.point∉closure ((Subtype.val : H.outside→M) '' H.cutComponent a)) :
    ∃ V : Set H.outside,IsPreconnected V ∧ Disjoint V (H.cutComponent a) ∧
      (Subtype.val : H.outside→M) '' V ∈ l.germ := by
  let K := closure ((Subtype.val : H.outside→M) '' H.cutComponent a)
  obtain ⟨D,⟨B,R⟩,_,J⟩ := l.actual
  have V0 (D : Set M) (DD : D⊆H.outside)
      (P : ∀ U∈𝓝 l.point,∃ V∈𝓝 l.point,V⊆U∧IsPreconnected (D∩V))
      (F : l.germ=𝓝[D] l.point) :
      ∃ V : Set H.outside,IsPreconnected V ∧ Disjoint V (H.cutComponent a) ∧
        (Subtype.val : H.outside→M) '' V ∈ l.germ := by
    obtain ⟨W,Wn,WK,WC⟩ := P Kᶜ (isClosed_closure.isOpen_compl.mem_nhds Z)
    let C := D∩W
    let V := (Subtype.val : H.outside→M) ⁻¹' C
    let i : C→H.outside := fun x=>⟨x.val,DD x.property.1⟩
    let _ : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp WC
    have ic : Continuous i := continuous_subtype_val.subtype_mk _
    have ie : range i=V := by
      ext x
      constructor
      · rintro ⟨q,rfl⟩
        exact q.property
      · intro X
        exact ⟨⟨x.val,X⟩,Subtype.ext rfl⟩
    have VI : (Subtype.val : H.outside→M) '' V=C := by
      ext x
      constructor
      · rintro ⟨z,Z,rfl⟩
        exact Z
      · intro X
        exact ⟨⟨x,DD X.1⟩,X,rfl⟩
    refine ⟨V,ie ▸ isPreconnected_range ic,?_,?_⟩
    · apply Set.disjoint_left.mpr
      intro x X Q
      have W' : x.val∈W := X.2
      exact WK W' (subset_closure ⟨x,Q,rfl⟩)
    · rw [VI,F]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds Wn)
  rcases R with h|h
  · rw [h] at J
    exact V0 B.pos B.pos_in B.pos_cofinal J
  · rw [h] at J
    exact V0 B.neg B.neg_in B.neg_cofinal J

/-- A pair of vertical contact germs approaching the same true
label automatically supplies the connected-patch input needed
to rechart the ordinary rim above or below the old cut. -/
theorem ClassificationInput.actualS1_same_original_label_tending_verticals_discharge_rim_connected_patch
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (s t : Filter ℝ) (f g : ℝ→H.outside)
    (F : Tendsto ((Subtype.val : H.outside→M) ∘ f) s l.germ)
    (G : Tendsto ((Subtype.val : H.outside→M) ∘ g) t l.germ)
    (Z : l.point∉closure ((Subtype.val : H.outside→M) '' H.cutComponent a)) :
    ∃ V : Set H.outside,IsPreconnected V ∧ Disjoint V (H.cutComponent a) ∧
      (∀ᶠ x in s,f x∈V) ∧ (∀ᶠ x in t,g x∈V) := by
  obtain ⟨V,C,R,O⟩ := H.actualS1_same_original_label_germ_supplies_connected_cut_free_exterior_room a l Z
  refine ⟨V,C,R,?_,?_⟩
  · exact (F.eventually O).mono (fun _ ⟨y,Y,E⟩=>(Subtype.ext E) ▸ Y)
  · exact (G.eventually O).mono (fun _ ⟨y,Y,E⟩=>(Subtype.ext E) ▸ Y)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_label_germ_supplies_connected_cut_free_exterior_room
#print axioms EMClassification.ClassificationInput.actualS1_same_original_label_tending_verticals_discharge_rim_connected_patch
