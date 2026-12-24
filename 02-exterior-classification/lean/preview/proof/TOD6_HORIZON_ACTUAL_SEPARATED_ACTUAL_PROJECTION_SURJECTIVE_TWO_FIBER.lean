import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_PAIR_HAUSDORFF_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem original_actual_side_germ_base_point_in_exterior_closure
    (E : Set X) (l : OriginalExteriorSideGerm (originalExteriorSideLabels E)) :
    l.point ∈ closure E := by
  obtain ⟨V,⟨B,hB⟩,hV,_⟩ := l.actual
  rcases hB with h|h
  · exact closure_mono B.pos_in (h ▸ hV)
  · exact closure_mono B.neg_in (h ▸ hV)

def originalActualExteriorSeparatedProjection
    (E : Set X) (l : OriginalExteriorSideGerm (originalExteriorSideLabels E)) :
    ↥(closure E) :=
  ⟨l.point,original_actual_side_germ_base_point_in_exterior_closure E l⟩

theorem original_actual_exterior_separated_projection_continuous (E : Set X) :
    Continuous (originalActualExteriorSeparatedProjection E) :=
  OriginalExteriorSideGerm.point_continuous.subtype_mk _

theorem original_actual_separated_projection_hits_every_closure_point
    (E : Set X) (hB : ∀ p ∈ closure E, OriginalLocalExteriorBranchPair E p) :
    Surjective (originalActualExteriorSeparatedProjection E) := by
  intro p
  let B := hB p p.2
  have h := original_corner_candidate_label_meets_one_actual_branch (p:X) E B.pos B.neg
    B.window E p.2 B.window_nhds Subset.rfl B.cover
  rcases h with h|h
  · let a : OriginalExteriorSideGerm (originalExteriorSideLabels E) :=
      ⟨p,𝓝[B.pos] (p:X),⟨B.pos,⟨B,Or.inl rfl⟩,closure_mono inter_subset_right h,rfl⟩⟩
    exact ⟨a,Subtype.ext rfl⟩
  · let a : OriginalExteriorSideGerm (originalExteriorSideLabels E) :=
      ⟨p,𝓝[B.neg] (p:X),⟨B.neg,⟨B,Or.inr rfl⟩,closure_mono inter_subset_right h,rfl⟩⟩
    exact ⟨a,Subtype.ext rfl⟩

theorem original_actual_separated_projection_no_three_distinct_labels
    (E : Set X) (p : X) (B : OriginalLocalExteriorBranchPair E p)
    (l m n : OriginalExteriorSideGerm (originalExteriorSideLabels E))
    (hl : l.point = p) (hm : m.point = p) (hn : n.point = p) :
    l = m ∨ l = n ∨ m = n := by
  have equal {x y : OriginalExteriorSideGerm (originalExteriorSideLabels E)}
      (hp : x.point = p) (hq : y.point = p) (hF : x.germ = y.germ) : x = y :=
    original_exterior_side_germs_eq_on_point_and_filter x y (hp.trans hq.symm) hF
  rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E p B l hl with a|a <;>
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E p B m hm with b|b <;>
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E p B n hn with c|c
  all_goals first
    | exact Or.inl (equal hl hm (a.2.trans b.2.symm))
    | exact Or.inr (Or.inl (equal hl hn (a.2.trans c.2.symm)))
    | exact Or.inr (Or.inr (equal hm hn (b.2.trans c.2.symm)))

end
end EMClassification
#print axioms EMClassification.originalActualExteriorSeparatedProjection
#print axioms EMClassification.original_actual_exterior_separated_projection_continuous
#print axioms EMClassification.original_actual_separated_projection_hits_every_closure_point
#print axioms EMClassification.original_actual_separated_projection_no_three_distinct_labels