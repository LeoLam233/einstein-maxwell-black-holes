import TOD4_TOD5_S1_ACTUAL_RAW_COMPACT_WIDENING_REDUCES_TO_ONLY_THE_TWO_TRUE_ORDINARY_ORBIT_EXCLUSIONS_R3
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_LAMBDA_LABEL_IS_APPROACHED_BY_THE_SAME_SECTION_COMPONENT_IN_EVERY_TRUE_LOCAL_INVERSE_TUBE_ROOM_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The two ordinary exclusions with the original chosen cut
made explicit. Every point of the compact phase carrier has a
label in the separated closure of that same cut component.
This is the actual C30R source needed by the infinite-affine
proof, and is not inferred from an arbitrary ambient old edge. -/
structure ActualS1SelectedTwoOrdinaryNoOrbitBranches
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior)
    (V : (x : M)→TVec x) (K : Set M) : Prop where
  future : ∀ W : Set M,IsCompact W→W⊆sliceEdge (range H.cut.inclusion)→W⊆H.Hplus→
    W⊆OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val) →
    ∀ c : ℝ→M×SpaceTimeModel,(∀ t,(c t).1∈W) →
      (∀ t,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K) →
      (∀ t,H.OriginalNormalizedNullAt V c t)→False
  past : ∀ W : Set M,IsCompact W→W⊆sliceEdge (range H.cut.inclusion)→W⊆H.Hminus→
    W⊆OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val) →
    ∀ c : ℝ→M×SpaceTimeModel,(∀ t,(c t).1∈W) →
      (∀ t,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K) →
      (∀ t,H.OriginalNormalizedNullAt V c t)→False

/-- The reduction already retains the actual compact original
physical support of every point of the normalized trajectory.
Intersecting the intermediate ordinary carrier with that
compact support keeps it compact and restores the original
chosen labels everywhere on the carrier. -/
theorem ClassificationInput.actualS1_compact_physical_phase_carrier_keeps_the_same_selected_cut_for_both_ordinary_exclusions
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior)
    (V : (x : M)→TVec x) (K : Set M) (Kc : IsCompact K)
    (selected : K⊆OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val))
    (P : ActualS1SelectedTwoOrdinaryNoOrbitBranches H x₀ V K) :
    ActualS1OriginalTwoOrdinaryNoOrbitBranches H V K := by
  have Kcl := Kc.isClosed
  constructor
  · intro W Wc We Wf c onW unit norm
    exact P.future (W∩K) (Wc.inter_right Kcl) (inter_subset_left.trans We)
      (inter_subset_left.trans Wf) (inter_subset_right.trans selected) c
      (fun t=>⟨onW t,(unit t).1⟩) unit norm
  · intro W Wc We Wp c onW unit norm
    exact P.past (W∩K) (Wc.inter_right Kcl) (inter_subset_left.trans We)
      (inter_subset_left.trans Wp) (inter_subset_right.trans selected) c
      (fun t=>⟨onW t,(unit t).1⟩) unit norm

omit [T2Space M] in
/-- The original labelled retained closure projects into the
ambient closure of the original old cut, including interior
labels as needed by the original compact-truncation proof. -/
theorem ClassificationInput.actualS1_chosen_labelled_old_cut_closure_projects_inside_the_original_cut_closure
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior) :
    ∀ l∈closure (H.otherEndActualSeparatedOriginalCut x₀.val),
      l.point∈closure (range H.cut.inclusion) := by
  let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  let π : L→M := OriginalExteriorSideGerm.point
  have sub : H.otherEndActualSeparatedOriginalCut x₀.val⊆π ⁻¹' closure (range H.cut.inclusion) := by
    rintro l ⟨x,X,E⟩
    change l.point∈closure (range H.cut.inclusion)
    rw [E]
    have X' : x∈H.cutInExterior := connectedComponentIn_subset _ _ X
    exact subset_closure X'
  have C := closure_minimal sub (isClosed_closure.preimage OriginalExteriorSideGerm.point_continuous)
  exact fun _ X=>C X

omit [T2Space M] in
/-- A point of the projected selected separated closure which
is not in the actual exterior has a genuine missing label of
that same selected cut. This is the pointwise Λ entry needed
by the ordinary infinite-affine argument. -/
theorem ClassificationInput.actualS1_selected_projected_closed_cut_point_outside_DOC_has_a_true_Lambda_label
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.cutInExterior) (p : M)
    (P : p∈OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val))
    (out : p∉H.outside) :
    ∃ l∈closure (H.otherEndActualSeparatedOriginalCut x₀.val) \ H.otherEndActualSeparatedOriginalCut x₀.val,
      l.point=p := by
  obtain ⟨l,L,E⟩ := P
  refine ⟨l,⟨L,?_⟩,E⟩
  rintro ⟨x,_,D⟩
  apply out
  rw [←E,D]
  exact x.property

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_compact_physical_phase_carrier_keeps_the_same_selected_cut_for_both_ordinary_exclusions
#print axioms EMClassification.ClassificationInput.actualS1_chosen_labelled_old_cut_closure_projects_inside_the_original_cut_closure
#print axioms EMClassification.ClassificationInput.actualS1_selected_projected_closed_cut_point_outside_DOC_has_a_true_Lambda_label
