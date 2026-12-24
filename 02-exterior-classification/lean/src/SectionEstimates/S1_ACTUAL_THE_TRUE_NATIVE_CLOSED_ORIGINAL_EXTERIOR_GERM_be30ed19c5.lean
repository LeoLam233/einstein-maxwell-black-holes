import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

/-- Suppose the open region written by a compact native chart is
relatively closed in the original exterior near the face and is
approached within the selected side. Cofinal connected original
branch rooms then put the *whole specified branch germ* in the
native region. This does not require the other original branch to
be absent or to have a different ambient base point. -/
theorem actualS1_the_native_region_that_closes_in_the_DOC_contains_the_whole_selected_germ
    {X : Type*} [TopologicalSpace X] (E : Set X) (p : X)
    (A : OriginalLocalExteriorBranchPair E p)
    (N R : Set X) (No : IsOpen N) (pN : p∈N) (Ro : IsOpen R)
    (backIn : ∀ z∈E∩N,z∈closure R→z∈R) (contact : p∈closure (A.pos∩R)) :
    ∃ U : Set X,IsOpen U∧p∈U∧U⊆N∧A.pos∩U⊆R := by
  obtain ⟨V,Vp,VN,VC⟩ := A.pos_cofinal N (No.mem_nhds pN)
  let other := N∩(closure R)ᶜ
  have otherO : IsOpen other := No.inter isClosed_closure.isOpen_compl
  have sep : Disjoint R other :=
    Set.disjoint_left.mpr (fun x X Y=>Y.2 (subset_closure X))
  have cover : A.pos∩V⊆R∪other := by
    intro z Z
    by_cases h : z∈closure R
    · exact Or.inl (backIn z ⟨A.pos_in Z.1,VN Z.2⟩ h)
    · exact Or.inr ⟨VN Z.2,h⟩
  obtain ⟨z,Z,C⟩ := mem_closure_iff_nhds.mp contact V Vp
  have all : A.pos∩V⊆R := by
    rcases original_connected_exterior_patch_selects_one_of_two_sides
        (A.pos∩V) R other VC Ro otherO sep cover with good|bad
    · exact good
    · exact (Set.disjoint_left.mp sep C.2 (bad ⟨C.1,Z⟩)).elim
  obtain ⟨U,UV,UO,Up⟩ := mem_nhds_iff.mp Vp
  exact ⟨U,UO,Up,UV.trans VN,(inter_subset_inter_right _ UV).trans all⟩

/-- The previous theorem works in a registered persistent family of
the same selected original label. Any subsequently prescribed true
physical window can be imposed on the returned whole germ. -/
theorem actualS1_selected_original_persistent_label_chooses_its_whole_native_DOC_side
    {X : Type*} [TopologicalSpace X] (E : Set X)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels E))
    (V W N R Q : Set X) (No : IsOpen N) (pN : l.point∈N)
    (Qo : IsOpen Q) (pQ : l.point∈Q) (Ro : IsOpen R)
    (same : ∃ A : OriginalLocalExteriorBranchPair E l.point,A.pos=V∧A.neg=W)
    (buffer : ∀ z∈E∩N,z∈closure R→z∈R)
    (contact : l.point∈closure (V∩R)) :
    ∃ U : Set X,IsOpen U∧l.point∈U∧U⊆N∩Q∧V∩U⊆R := by
  obtain ⟨A,rfl,_⟩ := same
  obtain ⟨U,Uo,pU,UN,source⟩ := actualS1_the_native_region_that_closes_in_the_DOC_contains_the_whole_selected_germ
    E l.point A N R No pN Ro buffer contact
  exact ⟨U∩Q,Uo.inter Qo,⟨pU,pQ⟩,inter_subset_inter UN (subset_refl _),
    (inter_subset_inter_right _ inter_subset_left).trans source⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_native_region_that_closes_in_the_DOC_contains_the_whole_selected_germ
#print axioms EMClassification.Tod4.actualS1_selected_original_persistent_label_chooses_its_whole_native_DOC_side
