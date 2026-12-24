import TOD4_TOD5_S1_ACTUAL_THE_TRUE_BAND_FRONTIER_SIDE_TESTS_PRODUCE_THE_OPEN_OVERLAP_AND_ORIGINAL_RELATIVELY_CLOSED_INTERFACE
import TOD4_TOD5_S1_ACTUAL_TRUE_GLUED_OLD_AND_NEW_SIDES_FROM_LOCAL_STRICT_LEVELS_EXCLUDE_REVERSE_CROSSING_IN_THE_ORIGINAL_DOC_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ActualS1LocalPhysicalSideClock (H : ClassificationInput (M:=M) (S:=S))
    (P F : Set H.outside) (z : H.outside) : Prop :=
  ∃ (O : Set M) (d : M→ℝ),IsOpen O∧z.val∈O∧d z.val=0∧
    ContMDiffOn STModel RModel 1 d O ∧
    (∀ y : H.outside,y.val∈O→(d y.val<0↔y∈P)∧(0<d y.val↔y∈F))∧
    ∀ y∈O,∀ v : TVec y,FutureCausal H.g H.timeDirection y v→(0:ℝ)<(mfderiv STModel RModel d y v : ℝ)

theorem ActualS1LocalPhysicalSideClock.congr_on_one_original_open_DOC_patch
    {H : ClassificationInput (M:=M) (S:=S)} {P F P' F' : Set H.outside} {z : H.outside}
    (C : ActualS1LocalPhysicalSideClock H P F z)
    (W : Set H.outside) (Wo : IsOpen W) (zW : z∈W)
    (agree : ∀ y∈W,(y∈P↔y∈P')∧(y∈F↔y∈F')) :
    ActualS1LocalPhysicalSideClock H P' F' z := by
  obtain ⟨O,d,Oo,zO,Z,DS,side,grow⟩ := C
  obtain ⟨U,Uo,E⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp Wo
  have zU : z.val∈U := by change z∈Subtype.val ⁻¹' U; rwa [E]
  refine ⟨O∩U,d,Oo.inter Uo,⟨zO,zU⟩,Z,DS.mono inter_subset_left,?_,?_⟩
  · intro y Y
    have yW : y∈W := by rw [←E]; exact Y.2
    exact ⟨(side y Y.1).1.trans (agree y yW).1,(side y Y.1).2.trans (agree y yW).2⟩
  · exact fun y Y=>grow y Y.1

set_option maxHeartbeats 2300000 in
/-- The true new interior of the band and its old outside glue
to one relatively closed acausal interface in the original
DOC. On the overlap either genuine local clock suffices; its
values need not coincide with those of the other clock. -/
theorem ClassificationInput.actualS1_real_old_and_new_physical_clocks_glue_an_acausal_relatively_closed_interface_on_the_formal_DOC
    (H : ClassificationInput (M:=M) (S:=S))
    (W P F : Set H.outside) (d : H.outside→ℝ)
    (Wo : IsOpen W) (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F) (dC : ContinuousOn d W)
    (rim : ∀ x∈frontier W,∀ᶠ y in 𝓝 x,y∈W→(d y<0↔y∈P)∧(0<d y↔y∈F))
    (old : ∀ x∈(P∪F)ᶜ,ActualS1LocalPhysicalSideClock H P F x)
    (new : ∀ x∈W,d x=0→ActualS1LocalPhysicalSideClock H (W∩{y|d y<0}) (W∩{y|0<d y}) x) :
    ∃ (U P' F' G : Set H.outside),IsOpen U∧IsOpen P'∧IsOpen F'∧IsClosed G ∧
      Disjoint P' F'∧ G=(P'∪F')ᶜ ∧ P'∪F'∪G=univ ∧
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
  have P : ∀ x y : H.outside,CausalPieceIn H.g H.timeDirection H.outside x y→x∈F'∪G→y∈F' :=
    H.actualS1_genuine_open_sides_and_local_physical_strict_definitions_keep_every_original_causal_piece_in_the_future_side
      P' F' G pO fO Di all C
  exact ⟨U,P',F',G,Uo,pO,fO,GC,Di,rfl,all,W',U',C,
    H.actualS1_genuine_glued_old_and_new_sides_with_strict_local_crossing_have_acausal_interface P' F' P⟩

end
end EMClassification
#print axioms EMClassification.ActualS1LocalPhysicalSideClock.congr_on_one_original_open_DOC_patch
#print axioms EMClassification.ClassificationInput.actualS1_real_old_and_new_physical_clocks_glue_an_acausal_relatively_closed_interface_on_the_formal_DOC

