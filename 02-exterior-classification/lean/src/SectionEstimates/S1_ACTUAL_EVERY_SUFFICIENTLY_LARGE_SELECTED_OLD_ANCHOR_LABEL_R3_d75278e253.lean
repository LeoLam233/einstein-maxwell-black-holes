import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_ORIGINAL_RADIAL_TRUNCATION_BUILDS_ITS_TRUE_HAUSDORFF_WEAK_GRAPH_BASE
import TOD6_HORIZON_ACTUAL_SEPARATED_CANONICAL_INTERIOR_HOMEOMORPH
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_LABELLED_WEAK_SUPPORT_IS_CLOSED_COMPACT_AND_READS_THE_OLD_CUT_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_BRANCH_PAIR_R9

namespace EMClassification
open Set Function Topology Tod4
open scoped Manifold Topology ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Every sufficiently far physical radial cut keeps the actual
label over the chosen original old cut point, whether or not that
old point itself belongs to the open marked tail. -/
theorem ClassificationInput.actualS1_every_far_original_marked_truncation_has_its_own_retained_original_anchor_label
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior) :
    ∃ (l : ActualS1OriginalLabel H) (R₀ : ℝ),H.R<R₀∧l.point=x.val.val∧
      ∀ R≥R₀,l∈H.actualS1SelectedTruncatedOldClosure x R := by
  classical
  let B (p : M) (P : p∈H.outside) : OriginalLocalExteriorBranchPair H.outside p :=
    Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure P))
  let l := originalActualExteriorCanonicalInterior H.outside B x.val
  have known : l∈H.otherEndActualSeparatedOriginalCut x.val := ⟨x.val,mem_connectedComponentIn x.property,rfl⟩
  have off :
      ∃ R₀>H.R,∀ R≥R₀,x.val.val∉endTail H.selectedEnd.ι R := by
    by_cases S : x.val.val∈endTail H.selectedEnd.ι (H.R+1)
    · obtain ⟨y,Y,E⟩ := S
      change H.R+1<‖y‖ at Y
      refine ⟨‖y‖+1,by linarith only [Y],?_⟩
      intro R RY inR
      obtain ⟨z,Z,F⟩ := inR
      change R<‖z‖ at Z
      have y₀ : H.selectedEnd.R₀<‖y‖ := H.beyond_original_radius.trans (by linarith only [Y])
      have z₀ : H.selectedEnd.R₀<‖z‖ :=
        H.beyond_original_radius.trans (by linarith only [Y,RY,Z])
      have yz : y=z := congrArg Subtype.val
        (H.selectedEnd.embedded.injective (show H.selectedEnd.ι y=H.selectedEnd.ι z from E.trans F.symm) :
          (⟨y,y₀⟩ : {v : SpaceModel // H.selectedEnd.R₀<‖v‖})=⟨z,z₀⟩)
      rw [←yz] at Z
      linarith only [RY,Z]
    · refine ⟨H.R+1,by linarith,?_⟩
      intro R RY inR
      obtain ⟨z,Z,F⟩ := inR
      exact S ⟨z,RY.trans_lt Z,F⟩
  obtain ⟨R₀,HR,far⟩ := off
  refine ⟨l,R₀,HR,rfl,?_⟩
  intro R RR
  exact subset_closure ⟨known,far R RR⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_every_far_original_marked_truncation_has_its_own_retained_original_anchor_label
