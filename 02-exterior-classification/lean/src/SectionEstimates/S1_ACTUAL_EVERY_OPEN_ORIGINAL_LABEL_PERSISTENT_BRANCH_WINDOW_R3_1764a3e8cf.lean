import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_INWARD_CONSTRAINT_ROOM_PERSISTS_AT_NEARBY_ORIGINAL_LABELS_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_LOCAL_PROJECTION_JOINT_LIFT_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- A true original branch model can be shrunk inside an arbitrary
open label window and an arbitrary ambient neighborhood of the
same physical point. The opposite label need not lie in that
open label window and is not added by this construction. -/
theorem ClassificationInput.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (l : L) (Q : Set L) (Y : Set M),IsOpen Q→l∈Q→IsOpen Y→l.point∈Y →
      ∃ U V W : Set M,
        IsOpen U∧IsOpen V∧U⊆Y∧V⊆H.outside ∧
        (∀ p∈U,∃ B : OriginalLocalExteriorBranchPair H.outside p,B.pos=V∧B.neg=W) ∧
        l∈OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V ∧
        (OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V:Set L)⊆Q := by
  intro L l Q Y Qo LQ Yo LY
  obtain ⟨D⟩ := H.original_exterior_actual_atlas_window_at_all_closure
    (original_actual_side_germ_base_point_in_exterior_closure H.outside l)
  have go (V W : Set M) (Vo : IsOpen V)
      (pair : ∀ p∈D.U,∃ B : OriginalLocalExteriorBranchPair H.outside p,B.pos=V∧B.neg=W)
      (lB : l∈OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) D.U V) :
      ∃ U V W : Set M,IsOpen U∧IsOpen V∧U⊆Y∧V⊆H.outside ∧
        (∀ p∈U,∃ B : OriginalLocalExteriorBranchPair H.outside p,B.pos=V∧B.neg=W) ∧
        l∈OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V ∧
        (OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V:Set L)⊆Q := by
    let A : Set L := OriginalExteriorSideGerm.sideWindow D.U V
    let σ : A→M := fun l=>l.val.point
    have E : IsEmbedding σ := original_actual_persistent_label_projection_is_embedding H.outside D.U V W pair
    let T : Set A := Subtype.val ⁻¹' Q
    have To : IsOpen T := Qo.preimage continuous_subtype_val
    obtain ⟨N,No,NQ⟩ := E.isInducing.isOpen_iff.mp To
    have lN : l.point∈N := by
      have L' : (⟨l,lB⟩ : A)∈T := LQ
      rw [←NQ] at L'
      exact L'
    let U := D.U∩(N∩Y)
    obtain ⟨B,R,_⟩ := pair l.point D.center
    have VE : V⊆H.outside := R ▸ B.pos_in
    refine ⟨U,V,W,D.openU.inter (No.inter Yo),Vo,fun _ X=>X.2.2,VE,?_ ,?_ ,?_⟩
    · intro p P
      exact pair p P.1
    · exact ⟨⟨lB.1,lN,LY⟩,lB.2⟩
    · intro l H
      have B : l∈A := ⟨H.1.1,H.2⟩
      have r : (⟨l,B⟩ : A)∈σ ⁻¹' N := H.1.2.1
      have R : (⟨l,B⟩ : A)∈T := NQ ▸ r
      exact R
  obtain ⟨B,R,S⟩ := D.pairing l.point D.center
  rcases original_actual_persistent_two_labels_cover_entire_projection_window
    H.outside D.U D.V D.W D.pairing D.center with J|J
  · exact go D.V D.W (R ▸ B.pos_open) D.pairing J
  · have swap (p : M) (X : p∈D.U) : ∃ B : OriginalLocalExteriorBranchPair H.outside p,
        B.pos=D.W∧B.neg=D.V := by
      obtain ⟨B,R,S⟩ := D.pairing p X
      exact ⟨B.swap,S,R⟩
    exact go D.W D.V (S ▸ B.neg_open) swap J

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_any_true_open_label_window_contains_a_persistent_original_physical_branch
