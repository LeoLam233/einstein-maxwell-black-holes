import TOD4_TOD5_S1_ACTUAL_ORIGINAL_SEPARATED_PROPER_PROJECTION_SUPPLIES_COMPACT_LABEL_BUFFERS_R2
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_SEPARATED_LABEL_ADMITS_NATIVE_SMOOTH_BUMP_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_ATLAS_WINDOW
import TOD6_HORIZON_ACTUAL_SEPARATED_LOCAL_PROJECTION_JOINT_LIFT_R3

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Every true original label, including either member of a
double fiber, has a branch window on which the same physical
projection is an embedding. -/
theorem ClassificationInput.actualS1_same_original_label_has_open_window_with_physically_embedded_projection
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ a : L,∃ V : Set L,IsOpen V ∧ a∈V ∧ IsEmbedding (fun x : V=>x.val.point) := by
  classical
  intro L a
  obtain ⟨U⟩ := H.original_exterior_actual_atlas_window_at_all_closure
    (original_actual_side_germ_base_point_in_exterior_closure H.outside a)
  obtain ⟨B,l,r⟩ := U.pairing a.point U.center
  have O (X : Set M) (Xo : IsOpen X) :
      IsOpen (OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U.U X) :=
    OriginalExteriorSideGerm.isOpen_side_window _ _ U.openU Xo
  rcases original_actual_persistent_two_labels_cover_entire_projection_window
    H.outside U.U U.V U.W U.pairing U.center with A|A
  · exact ⟨_,O U.V (l ▸ B.pos_open),A,
      original_actual_persistent_label_projection_is_embedding H.outside U.U U.V U.W U.pairing⟩
  · have swap (p : M) (X : p∈U.U) : ∃ J : OriginalLocalExteriorBranchPair H.outside p,
        J.pos=U.W ∧ J.neg=U.V := by
      obtain ⟨J,A,B⟩ := U.pairing p X
      exact ⟨J.swap,B,A⟩
    exact ⟨_,O U.W (r ▸ B.neg_open),A,
      original_actual_persistent_label_projection_is_embedding H.outside U.U U.W U.V swap⟩

variable [T2Space M]

/-- A smooth-germ cutoff from the actual exterior alone, in
an arbitrary specified open neighbourhood of its actual label.
In particular there is no supplied auxiliary chart cover. -/
theorem ClassificationInput.actualS1_original_label_cutoff_supported_in_any_true_open_room
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (a : L) (O : Set L),IsOpen O→a∈O→
      ∃ φ : L→ℝ,Continuous φ ∧ tsupport φ⊆O ∧
        (∀ᶠ x in 𝓝 a,φ x=1) ∧ (∀ x,φ x∈Icc (0:ℝ) 1) ∧
        ∀ x,∃ b : M→ℝ,ContMDiff STModel 𝓘(ℝ) ∞ b ∧ φ=ᶠ[𝓝 x] b ∘ (fun y : L=>y.point) := by
  intro L a O Oo A
  obtain ⟨V,Vo,AV,E⟩ := H.actualS1_same_original_label_has_open_window_with_physically_embedded_projection a
  obtain ⟨Q,_,Qc,AQ,QV⟩ := H.actualS1_original_proper_projection_supplies_closed_buffer_in_any_true_label_window
    a (V∩O) (Vo.inter Oo) ⟨AV,A⟩
  obtain ⟨φ,φc,Qφ,φ1,φI,φS⟩ := H.actualS1_branch_supported_smooth_native_bump
    (fun x : L=>x.point) OriginalExteriorSideGerm.point_continuous V Q Vo Qc (QV.trans inter_subset_left) E a AQ
  exact ⟨φ,φc,Qφ.trans (QV.trans inter_subset_right),φ1,φI,φS⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_label_has_open_window_with_physically_embedded_projection
#print axioms EMClassification.ClassificationInput.actualS1_original_label_cutoff_supported_in_any_true_open_room
