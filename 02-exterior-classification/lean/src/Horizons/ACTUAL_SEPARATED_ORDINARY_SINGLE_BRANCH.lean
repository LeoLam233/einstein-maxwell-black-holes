import TOD6_HORIZON_ACTUAL_SEPARATED_PHYSICAL_EXTERIOR_BRANCH_PAIR
open Set Filter
open scoped Topology
namespace EMClassification
variable {X : Type*} [TopologicalSpace X]
noncomputable section

def originalLocalExteriorBranchPairOfSingle
    (E : Set X) (p : X) (V W : Set X) (hW : W ∈ 𝓝 p)
    (hV : IsOpen V) (hVE : V ⊆ E) (hCov : E∩W ⊆ V)
    (hC : ∀ U ∈ 𝓝 p, ∃ U' ∈ 𝓝 p, U' ⊆ U ∧ IsPreconnected (V ∩ U')) :
    OriginalLocalExteriorBranchPair E p where
  pos := V
  neg := ∅
  window := W
  window_nhds := hW
  pos_open := hV
  neg_open := isOpen_empty
  disjoint_sides := disjoint_empty _
  pos_in := hVE
  neg_in := empty_subset _
  cover := fun x hx => Or.inl (hCov hx)
  pos_cofinal := hC
  neg_cofinal := fun U hu => ⟨U,hu,Subset.rfl,by simpa only [empty_inter] using
    (isPreconnected_empty : IsPreconnected (∅ : Set X))⟩

end
end EMClassification
#print axioms EMClassification.originalLocalExteriorBranchPairOfSingle
