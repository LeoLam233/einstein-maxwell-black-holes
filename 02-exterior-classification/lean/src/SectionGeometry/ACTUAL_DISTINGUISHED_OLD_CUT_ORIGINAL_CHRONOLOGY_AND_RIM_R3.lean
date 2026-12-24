import TOD4_S1_ACTUAL_ORIGINAL_TIMELIKE_PIECES_RETAIN_FUTURE_SIDE_R7
import TOD4_S1_ACTUAL_PHYSICAL_OPEN_SIDES_ARE_CHRONOLOGICAL_FROM_SAME_CUT_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The distinguished old section has its two original physical
past/future sides from the input alone. The same chosen signs
are recognized on the whole ambient rim and in its genuine
cooriented Lorentz rooms. -/
theorem ClassificationInput.actualS1_distinguished_old_cut_has_original_chronological_sides_and_rim
    (H : ClassificationInput (M:=M) (S:=S)) (u : H.FarLabel) :
    let C := H.cutComponent (H.actualTailCut u).val
    ∃ P F : Set H.outside, IsOpen P ∧ IsOpen F ∧ Disjoint P F ∧
      Disjoint P C ∧ Disjoint F C ∧ P∪F∪C=univ ∧
      P={p | ∃ z : C,Chronological H.g H.timeDirection p.val z.val.val} ∧
      F={p | ∃ z : C,Chronological H.g H.timeDirection z.val.val p.val} ∧
      (∀ z∈closure ((Subtype.val : H.outside→M) '' C),∀ p : H.outside,
        (Chronological H.g H.timeDirection p.val z→p∈P) ∧
        (Chronological H.g H.timeDirection z p.val→p∈F)) ∧
      ∀ x : C,∃ I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion),
        x.val.val∈I.U ∧ ∀ᶠ y in 𝓝 x.val,
        y.val∈I.U ∧ (y∈C↔I.clock y.val=0) ∧
        (y∈P↔I.clock y.val<0) ∧ (y∈F↔0<I.clock y.val) := by
  intro C
  let a := (H.actualTailCut u).val
  obtain ⟨P,F,Po,Fo,PF,PC,FC,cov,loc⟩ :=
    H.actualS1_old_cut_global_sides_keep_same_future_clocks a (H.actualTailCut u).property
  have ordered := H.actualS1_finite_original_timelike_pieces_preserve_both_cut_sides
    a P F Po Fo PF cov loc
  have forward (x y : H.outside) (X : Chronological H.g H.timeDirection x.val y.val) (Y : x∈F) :=
    (ordered x y X).1 Y
  have backward (x y : H.outside) (X : Chronological H.g H.timeDirection x.val y.val) (Y : y∈P) :=
    (ordered x y X).2 Y
  obtain ⟨past,future⟩ := H.actualS1_distinguished_true_sides_read_as_original_chronology u
    P F Po Fo PF PC FC cov forward backward
  refine ⟨P,F,Po,Fo,PF,PC,FC,cov,past,future,?_,loc⟩
  intro z Z x
  exact H.actualS1_original_timelike_rim_reads_closed_cut_side a P F PC FC cov forward backward z Z x

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_distinguished_old_cut_has_original_chronological_sides_and_rim