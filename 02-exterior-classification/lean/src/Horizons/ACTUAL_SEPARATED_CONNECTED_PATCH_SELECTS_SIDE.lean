import Mathlib.Topology.Connected.Basic

open Set
namespace EMClassification
variable {X : Type*} [TopologicalSpace X]

/-- A genuinely connected smaller exterior patch cannot merge the
two disjoint original open side labels in the larger chart. -/
theorem original_connected_exterior_patch_selects_one_of_two_sides
    (S U V : Set X) (hS : IsPreconnected S) (hU : IsOpen U) (hV : IsOpen V)
    (hDis : Disjoint U V) (hCover : S ⊆ U∪V) :
    S ⊆ U ∨ S ⊆ V := by
  classical
  by_cases h : S ⊆ U
  · exact Or.inl h
  · right
    have h' : ∃ x, x ∈ S ∧ x ∉ U := by simpa only [not_subset] using h
    obtain ⟨x,hxS,hxU⟩ := h'
    have hxV : x ∈ V := (hCover hxS).resolve_left hxU
    intro y hyS
    by_contra hyV
    have hyU : y ∈ U := (hCover hyS).resolve_right hyV
    obtain ⟨z,_,hzUV⟩ := hS U V hU hV hCover ⟨y,hyS,hyU⟩ ⟨x,hxS,hxV⟩
    exact (disjoint_left.mp hDis) (a := z) hzUV.1 hzUV.2

end EMClassification
#print axioms EMClassification.original_connected_exterior_patch_selects_one_of_two_sides
