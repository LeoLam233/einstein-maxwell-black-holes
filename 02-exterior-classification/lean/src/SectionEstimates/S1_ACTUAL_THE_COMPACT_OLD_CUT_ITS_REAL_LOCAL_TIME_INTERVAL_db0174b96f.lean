import TOD4_TOD5_S1_ACTUAL_FINITE_SAME_SELECTED_OLD_CUT_CONTACT_GERMS_PRODUCE_ONE_COMPACT_EMBEDDED_WEAK_GRAPH_ON_A_BUFFER
import TOD4_TOD5_S1_ACTUAL_ANY_ACTUAL_OLD_CUT_REPRESENTATIVE_OF_THE_SHORT_CLASS_REAPPEARS_AT_ITS_OWN_CLOCK_IN_THE_TRUE_LARGER_PRODUCT

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Around one compact embedded original cut label, choose a
whole closed transverse buffer so that every retained old
representative projecting there is in the actual smaller
working time interval. This is distinct from knowing that
every representative is in the larger short-flow product.
It pays the center anchor for comparing two weak heights on
the precise common positive-gap and collapsed fibres. -/
theorem actualS1_finite_native_transverse_buffers_keep_all_nearby_original_cut_representative_clocks_inside_their_own_true_interval
    {C Y : Type*} [TopologicalSpace C] [TopologicalSpace Y] [LocallyCompactSpace Y]
    (p : C→Y) (P : IsClosedEmbedding p) (τ : C→ℝ) (TC : Continuous τ)
    (x : C) (V : Set Y) (Vo : IsOpen V) (XV : p x∈V)
    (I : Set ℝ) (Io : IsOpen I) (XI : τ x∈I) :
    ∃ B : Set Y,IsCompact B∧p x∈interior B∧B⊆V∧
      ∀ y : C,p y∈B→τ y∈I := by
  let A : Set C := τ ⁻¹' Iᶜ
  have AC : IsClosed A := Io.isClosed_compl.preimage TC
  let U := V∩(p '' A)ᶜ
  have UO : IsOpen U := Vo.inter (P.isClosedMap A AC).isOpen_compl
  have xU : p x∈U := by
    refine ⟨XV,?_⟩
    rintro ⟨y,Y,E⟩
    have YX : y=x := P.isEmbedding.injective E
    exact (YX ▸ Y) XI
  obtain ⟨B,BC,XB,BU⟩ := exists_compact_subset UO xU
  refine ⟨B,BC,XB,BU.trans inter_subset_left,?_⟩
  intro y Y
  by_contra N
  exact (BU Y).2 ⟨y,N,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finite_native_transverse_buffers_keep_all_nearby_original_cut_representative_clocks_inside_their_own_true_interval

