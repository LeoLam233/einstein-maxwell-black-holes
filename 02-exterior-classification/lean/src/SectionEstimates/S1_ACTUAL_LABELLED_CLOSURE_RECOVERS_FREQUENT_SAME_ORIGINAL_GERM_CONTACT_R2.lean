import TOD4_TOD5_S1_ACTUAL_ORIGINAL_LABELLED_WEAK_SUPPORT_IS_CLOSED_COMPACT_AND_READS_THE_OLD_CUT_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_INTERIOR_CANONICAL_GERM_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- An old-side approach in the separated closure must be
frequent in that very same retained exterior germ. The
argument uses a genuine branch neighbourhood, so an approach
through the other label of a double point does not count. -/
theorem ClassificationInput.actualS1_labelled_closure_forces_frequent_same_original_germ_contact
    (H : ClassificationInput (M:=M) (S:=S)) (C : Set H.outside) (l : ActualS1OriginalLabel H)
    (L : l∈closure (actualS1OriginalInteriorLabels H C)) :
    ∃ᶠ q in l.germ,q∈(Subtype.val : H.outside→M) '' C := by
  intro n
  obtain ⟨V,⟨B,BV⟩,_,eq⟩ := l.actual
  have Vo : IsOpen V := by
    rcases BV with e|e
    · exact e.symm ▸ B.pos_open
    · exact e.symm ▸ B.neg_open
  have vG : V∈l.germ := by rw [eq]; exact self_mem_nhdsWithin
  rw [eq] at n
  obtain ⟨W,Wn,WR⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp n
  obtain ⟨U,UW,Uo,lu⟩ := _root_.mem_nhds_iff.mp Wn
  let Q := (OriginalExteriorSideGerm.baseOpen U : Set (ActualS1OriginalLabel H)) ∩
    OriginalExteriorSideGerm.germOpen V
  have Qo : IsOpen Q := (OriginalExteriorSideGerm.isOpen_base U Uo).inter
    (OriginalExteriorSideGerm.isOpen_germ V Vo)
  have Ql : l∈Q := ⟨lu,vG⟩
  obtain ⟨q,qu,qC⟩ := mem_closure_iff_nhds.mp L Q (Qo.mem_nhds Ql)
  obtain ⟨y,Y,eqY⟩ := qC
  have Eq : q.germ=𝓝 q.point := original_exterior_interior_all_label_filters_are_actual_nhds H.outside q
    (eqY ▸ y.property)
  have Vq : V∈q.germ := qu.2
  rw [Eq] at Vq
  exact WR ⟨UW qu.1,mem_of_mem_nhds Vq⟩ ⟨y,Y,eqY⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_labelled_closure_forces_frequent_same_original_germ_contact
