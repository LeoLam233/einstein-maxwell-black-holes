import TOD6_HORIZON_ACTUAL_SEPARATED_INTERIOR_CANONICAL_GERM_R3
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

def originalActualExteriorCanonicalInterior
    (E : Set X) (B : ∀ x ∈ E, OriginalLocalExteriorBranchPair E x)
    (x : ↥E) : OriginalExteriorSideGerm (originalExteriorSideLabels E) where
  point := x
  germ := 𝓝 (x:X)
  actual := by
    let P := B x x.2
    have hw : (x:X) ∈ P.window := mem_of_mem_nhds P.window_nhds
    rcases P.cover ⟨x.2,hw⟩ with h|h
    · refine ⟨P.pos,⟨P,Or.inl rfl⟩,subset_closure h,?_⟩
      exact (original_local_branch_pair_interior_one_germ E x x.2 P P.pos
        (Or.inl rfl) (subset_closure h)).symm
    · refine ⟨P.neg,⟨P,Or.inr rfl⟩,subset_closure h,?_⟩
      exact (original_local_branch_pair_interior_one_germ E x x.2 P P.neg
        (Or.inr rfl) (subset_closure h)).symm

theorem original_actual_canonical_interior_continuous
    (E : Set X) (B : ∀ x ∈ E, OriginalLocalExteriorBranchPair E x) :
    Continuous (originalActualExteriorCanonicalInterior E B) := by
  change @Continuous ↥E (OriginalExteriorSideGerm (originalExteriorSideLabels E)) _
    (TopologicalSpace.generateFrom (OriginalExteriorSideGerm.subbasis (originalExteriorSideLabels E)))
    (originalActualExteriorCanonicalInterior E B)
  rw [continuous_generateFrom_iff]
  intro W hW
  rcases hW with ⟨U,hU,rfl⟩|⟨U,_,rfl⟩
  · exact hU.preimage continuous_subtype_val
  · change IsOpen {x : ↥E | U ∈ 𝓝 (x:X)}
    have hEq : {x : ↥E | U ∈ 𝓝 (x:X)} = Subtype.val ⁻¹' interior U := by
      ext x
      exact mem_interior_iff_mem_nhds.symm
    rw [hEq]
    exact isOpen_interior.preimage continuous_subtype_val

def originalActualExteriorInteriorHomeomorph
    (E : Set X) (B : ∀ x ∈ E, OriginalLocalExteriorBranchPair E x) :
    ↥E ≃ₜ ↥{l : OriginalExteriorSideGerm (originalExteriorSideLabels E) | l.point ∈ E} where
  toFun x := ⟨originalActualExteriorCanonicalInterior E B x,x.2⟩
  invFun l := ⟨l.val.point,l.2⟩
  left_inv _ := rfl
  right_inv l := by
    apply Subtype.ext
    apply original_exterior_side_germs_eq_on_point_and_filter
    · rfl
    · exact (original_exterior_interior_all_label_filters_are_actual_nhds E l.val l.2).symm
  continuous_toFun := (original_actual_canonical_interior_continuous E B).subtype_mk _
  continuous_invFun :=
    (OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val).subtype_mk _

end
end EMClassification
#print axioms EMClassification.originalActualExteriorCanonicalInterior
#print axioms EMClassification.original_actual_canonical_interior_continuous
#print axioms EMClassification.originalActualExteriorInteriorHomeomorph