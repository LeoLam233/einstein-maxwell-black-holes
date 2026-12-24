import TOD6_OTHER_END_ACTUAL_A_COMPACT_MARKED_ORBIT_HAS_FINITE_CLOSED_PHASE_PIECES_LYING_STRICTLY_IN_ITS_CHOSEN_NATIVE_SPACETIME_CHARTS
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Global compactness of the *full* collection, without continuous
choice of a frame, a distinguished chart or a base lift. -/
theorem other_end_actual_compact_per_chart_fiber_carriers_give_the_entire_native_compact_frame_carrier
    {P Z:Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P] [TopologicalSpace Z]
    (F:P→Set Z) (U:P→Set P) (hU:∀ x,U x∈𝓝 x)
    (hLocal:∀ x:P,∀ C:Set P,IsClosed C → IsCompact C → C⊆U x →
      IsCompact {z:C×Z | z.2∈F z.1.val}) :
    IsCompact {z:P×Z | z.2∈F z.1} := by
  classical
  obtain ⟨C,I,hC,hCover⟩:=other_end_actual_compact_native_marked_phases_have_finitely_many_closed_patches_inside_their_chosen_chart_neighborhoods U hU
  let T:=fun x:P => {z:P×Z | z.1∈C x ∧ z.2∈F z.1}
  have hT (x:P) : IsCompact (T x) := by
    let f:=fun z:C x×Z => (z.1.val,z.2)
    have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hi : f '' {z:C x×Z | z.2∈F z.1.val}=T x := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.1.property,hw⟩
      · rintro ⟨hz,hw⟩
        exact ⟨(⟨z.1,hz⟩,z.2),hw,rfl⟩
    rw [←hi]
    exact (hLocal x (C x) (hC x).1 (hC x).2.1 (hC x).2.2).image hf
  have hi : (⋃ x∈I,T x)={z:P×Z | z.2∈F z.1} := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,ht⟩:=mem_iUnion.mp hz
      obtain ⟨_,hx⟩:=mem_iUnion.mp ht
      exact hx.2
    · intro hz
      obtain ⟨x,hx,hz'⟩:=hCover z.1
      have hC' : interior (C x) ⊆ C x := interior_subset
      exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,⟨hC' hz',hz⟩⟩⟩
  rw [←hi]
  have hFin (J:Finset P) : IsCompact (⋃ x∈J,T x) := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J hi ih =>
      have hEq : (⋃ x∈insert i J,T x)=T i∪(⋃ x∈J,T x) := by simp
      rw [hEq]
      exact (hT i).union ih
  exact hFin I

end
end EMClassification
#print axioms EMClassification.other_end_actual_compact_per_chart_fiber_carriers_give_the_entire_native_compact_frame_carrier
