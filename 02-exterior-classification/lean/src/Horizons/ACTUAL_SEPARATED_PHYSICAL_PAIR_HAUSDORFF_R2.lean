import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR
import TOD6_HORIZON_ACTUAL_SEPARATED_EXTERIOR_SIDE_GERM_HAUSDORFF_R2
open Set Filter
open scoped Topology
namespace EMClassification
variable {X : Type*} [TopologicalSpace X] [T2Space X]
noncomputable section

omit [T2Space X] in theorem original_exterior_side_germs_eq_on_point_and_filter
    {sheets : X → Set (Set X)} (x y : OriginalExteriorSideGerm sheets)
    (hp : x.point = y.point) (hG : x.germ = y.germ) : x = y := by
  cases x
  cases y
  cases hp
  cases hG
  rfl

theorem original_physical_exterior_separated_Hausdorff_from_actual_local_pairs
    (E : Set X) (B : ∀ p ∈ closure E, OriginalLocalExteriorBranchPair E p) :
    T2Space (OriginalExteriorSideGerm (originalExteriorSideLabels E)) := by
  apply OriginalExteriorSideGerm.t2_from_disjoint_same_base_sides
  intro x y hNe hp
  have hc : x.point ∈ closure E := by
    obtain ⟨V,hV,hCl,_⟩ := x.actual
    obtain ⟨A,hA⟩ := hV
    rcases hA with h|h
    · rw [h] at hCl; exact closure_mono A.pos_in hCl
    · rw [h] at hCl; exact closure_mono A.neg_in hCl
  let A := B x.point hc
  rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E x.point A x rfl with hx|hx <;>
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs E x.point A y hp.symm with hy|hy
  · exact (hNe (original_exterior_side_germs_eq_on_point_and_filter x y hp (hx.2.trans hy.2.symm))).elim
  · exact ⟨A.pos,A.neg,A.pos_open,A.neg_open,by rw [hx.2]; exact self_mem_nhdsWithin,
      by rw [hy.2]; exact self_mem_nhdsWithin,A.disjoint_sides⟩
  · exact ⟨A.neg,A.pos,A.neg_open,A.pos_open,by rw [hx.2]; exact self_mem_nhdsWithin,
      by rw [hy.2]; exact self_mem_nhdsWithin,A.disjoint_sides.symm⟩
  · exact (hNe (original_exterior_side_germs_eq_on_point_and_filter x y hp (hx.2.trans hy.2.symm))).elim

end
end EMClassification
#print axioms EMClassification.original_exterior_side_germs_eq_on_point_and_filter
#print axioms EMClassification.original_physical_exterior_separated_Hausdorff_from_actual_local_pairs
