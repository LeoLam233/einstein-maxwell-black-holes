import TOD4_TOD5_S1_ACTUAL_REAL_OLD_AND_NEW_PHYSICAL_CLOCKS_GLUE_ONE_ACAUSAL_RELATIVELY_CLOSED_INTERFACE_IN_THE_ORIGINAL_DOC

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2300000 in
/-- The true new interior of the band and its old outside glue
to one relatively closed acausal interface in the original
DOC. On the overlap either genuine local clock suffices; its
values need not coincide with those of the other clock. -/
theorem ClassificationInput.actualS1_gluing_the_actual_new_and_old_physical_clocks_keeps_the_exact_open_cover_and_records_where_new_points_can_occur
    (H : ClassificationInput (M:=M) (S:=S))
    (W P F : Set H.outside) (d : H.outside→ℝ)
    (Wo : IsOpen W) (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F) (dC : ContinuousOn d W)
    (rim : ∀ x∈frontier W,∀ᶠ y in 𝓝 x,y∈W→(d y<0↔y∈P)∧(0<d y↔y∈F))
    (old : ∀ x∈(P∪F)ᶜ,ActualS1LocalPhysicalSideClock H P F x)
    (new : ∀ x∈W,d x=0→ActualS1LocalPhysicalSideClock H (W∩{y|d y<0}) (W∩{y|0<d y}) x) :
    ∃ (U P' F' G : Set H.outside),IsOpen U∧IsOpen P'∧IsOpen F'∧IsClosed G ∧
      W∪U=univ ∧ G⊆W∪(P∪F)ᶜ ∧ Disjoint P' F'∧ G=(P'∪F')ᶜ ∧ P'∪F'∪G=univ ∧
      (∀ x∈W,(x∈P'↔d x<0)∧(x∈F'↔0<d x)∧(x∈G↔d x=0))∧
      (∀ x∈U,(x∈P'↔x∈P)∧(x∈F'↔x∈F)∧(x∈G↔x∉P∧x∉F)) ∧
      (∀ x∈G,ActualS1LocalPhysicalSideClock H P' F' x)∧
      ∀ x y : H.outside,x∈G→y∈G→CausalIn H.g H.timeDirection H.outside x y→x=y := by
  obtain ⟨U,Uo,cover,_,pO,fO,Di,GC,all,W',U'⟩ :=
    actualS1_agreement_near_the_true_band_frontier_constructs_the_actual_open_cover_and_its_closed_glued_interface
      W P F d Wo Po Fo PF dC rim
  let P' := actualS1BandPast W U P d
  let F' := actualS1BandFuture W U F d
  let G := actualS1BandInterface W U P F d
  have C (x : H.outside) (X : x∈G) : ActualS1LocalPhysicalSideClock H P' F' x := by
    have E : x∈W∪U := by rw [cover]; exact mem_univ _
    rcases E with A|B
    · have dz := (W' x A).2.2.mp X
      apply (new x A dz).congr_on_one_original_open_DOC_patch W Wo A
      intro y Y
      have K := W' y Y
      exact ⟨(and_iff_right Y).trans K.1.symm,(and_iff_right Y).trans K.2.1.symm⟩
    · have dx := (U' x B).2.2.mp X
      have X' : x∈(P∪F)ᶜ := fun W'=>W'.elim dx.1 dx.2
      exact (old x X').congr_on_one_original_open_DOC_patch U Uo B
        (fun y Y=>⟨(U' y Y).1.symm,(U' y Y).2.1.symm⟩)
  have propagates : ∀ x y : H.outside,CausalPieceIn H.g H.timeDirection H.outside x y→x∈F'∪G→y∈F' :=
    H.actualS1_genuine_open_sides_and_local_physical_strict_definitions_keep_every_original_causal_piece_in_the_future_side
      P' F' G pO fO Di all C
  have keep : G⊆W∪(P∪F)ᶜ := by
    intro x X
    have B : x∈W∪U := by rw [cover]; exact mem_univ _
    rcases B with H'|I
    · exact Or.inl H'
    · have E := (U' x I).2.2.mp X
      exact Or.inr (fun A=>A.elim E.1 E.2)
  exact ⟨U,P',F',G,Uo,pO,fO,GC,cover,keep,Di,rfl,all,W',U',C,
    H.actualS1_genuine_glued_old_and_new_sides_with_strict_local_crossing_have_acausal_interface P' F' propagates⟩


end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_gluing_the_actual_new_and_old_physical_clocks_keeps_the_exact_open_cover_and_records_where_new_points_can_occur
