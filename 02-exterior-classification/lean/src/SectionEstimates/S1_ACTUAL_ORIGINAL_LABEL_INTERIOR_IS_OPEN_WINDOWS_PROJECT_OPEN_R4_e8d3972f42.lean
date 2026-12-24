import TOD4_TOD5_S1_ACTUAL_EVERY_OPEN_ORIGINAL_LABEL_NEIGHBOURHOOD_CONTAINS_A_TRUE_PERSISTENT_BRANCH_WINDOW_R3
import TOD6_HORIZON_ACTUAL_SEPARATED_DENSE_ACTUAL_INTERIOR
import TOD6_HORIZON_ACTUAL_SEPARATED_INTERIOR_CANONICAL_GERM_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- The actual labelled interior is dense in the separated
closure and the interior portion of an arbitrary open label
room projects to an ambient open subset of the actual exterior.
In particular, neither assertion chooses or inserts a missing
opposite branch over a boundary point. -/
theorem ClassificationInput.actualS1_original_label_interior_dense_and_true_open_parts_project_open
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let I : Set L := {l | l.point∈H.outside}
    Dense I ∧ ∀ Q : Set L,IsOpen Q→IsOpen ((fun l : L=>l.point) '' (Q∩I)) := by
  intro L I
  constructor
  · apply original_actual_separated_interior_dense_from_persistent_labeled_windows H.outside
    intro l
    obtain ⟨U,V,W,Uo,_,_,VE,BR,lU,_⟩ :=
      H.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch l univ univ
        isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)
    exact ⟨U,V,W,Uo,VE,lU,BR⟩
  · intro Q Qo
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨l,⟨lQ,lI⟩,rfl⟩
    obtain ⟨U,V,W,Uo,Vo,_,VE,BR,lU,UQ⟩ :=
      H.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch l Q univ
        Qo lQ isOpen_univ (mem_univ _)
    have Vn : V∈𝓝 l.point := by
      have R : V∈l.germ := lU.2
      rwa [original_exterior_interior_all_label_filters_are_actual_nhds H.outside l lI] at R
    have mp (x : M) (X : x∈U∩V) : x∈(fun l : L=>l.point) '' (Q∩I) := by
      obtain ⟨B,Bread⟩ := original_actual_persistent_branch_label_lifts_closed_window_reads_point
        H.outside U V W BR
      let z : ↥(closure V∩U) := ⟨x,subset_closure X.2,X.1⟩
      let b := B z
      have eb : b.val.point=x := by
        have E := Bread b
        exact E.symm.trans (congrArg Subtype.val (B.symm_apply_apply z))
      exact ⟨b.val,⟨UQ b.property,by change b.val.point∈H.outside; rw [eb]; exact VE X.2⟩,eb⟩
    exact mem_of_superset ((Uo.inter Vo).mem_nhds ⟨lU.1,mem_of_mem_nhds Vn⟩) mp

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_label_interior_dense_and_true_open_parts_project_open
