import TOD4_TOD5_S1_ACTUAL_ORIGINAL_SEPARATED_PROPER_PROJECTION_SUPPLIES_COMPACT_LABEL_BUFFERS_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Enlarge the same compact source cut by a compact labelled
carrier inside any prescribed genuine open label window. Both
the carrier and its interior are in the separated space. No
ambient compact neighborhood is substituted for the labels. -/
theorem ClassificationInput.actualS1_original_compact_label_cut_has_one_larger_true_compact_carrier
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ C W : Set L,IsCompact C→IsOpen W→C⊆W→
      ∃ K : Set L,IsCompact K∧IsClosed K∧C⊆interior K∧K⊆W := by
  classical
  intro L C W Cc Wo CW
  choose Q Qc Qcl Qi QW using fun x : C=>
    H.actualS1_original_proper_projection_supplies_closed_buffer_in_any_true_label_window x.val W Wo (CW x.property)
  let U (x : C) := interior (Q x)
  have cov : C⊆⋃ x : C,U x := fun y Y=>mem_iUnion.mpr ⟨⟨y,Y⟩,Qi ⟨y,Y⟩⟩
  obtain ⟨J,CJ⟩ := Cc.elim_finite_subcover U (fun _=>isOpen_interior) cov
  have fin (F : Finset C) :
      IsCompact (⋃ j∈F,Q j) ∧ IsClosed (⋃ j∈F,Q j) ∧ (⋃ j∈F,Q j)⊆W := by
    induction F using Finset.induction_on with
    | empty => exact ⟨by simp,by simp,by simp⟩
    | @insert j J' J0 IH =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(Qc j).union IH.1,(Qcl j).union IH.2.1,union_subset (QW j) IH.2.2⟩
  let K := ⋃ j∈J,Q j
  have CK : C⊆interior K := by
    intro x X
    obtain ⟨j,J'⟩ := mem_iUnion.mp (CJ X)
    obtain ⟨I,Y⟩ := mem_iUnion.mp J'
    have QK : Q j⊆K := fun y Z=>mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨I,Z⟩⟩
    exact interior_mono QK Y
  exact ⟨K,(fin J).1,(fin J).2.1,CK,(fin J).2.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_compact_label_cut_has_one_larger_true_compact_carrier
