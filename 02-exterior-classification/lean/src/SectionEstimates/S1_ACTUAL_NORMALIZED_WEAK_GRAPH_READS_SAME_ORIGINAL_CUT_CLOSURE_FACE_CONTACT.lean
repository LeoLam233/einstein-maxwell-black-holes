import TOD4_TOD5_S1_ACTUAL_SELECTED_NORMALIZED_ORIGINAL_CORNER_KEEPS_THE_GLOBAL_OLD_SIDES_R2
import TOD4_S1_ACTUAL_CLOSED_OLD_CUT_PHYSICAL_ENDPOINT_WRITES_RIM_SIDE
import TOD4_S1_ACTUAL_ORIGINAL_TIMELIKE_PIECES_RETAIN_FUTURE_SIDE_R7

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ActualS1OriginalNormalizedCornerWeakRoom
variable {H : ClassificationInput (M:=M) (S:=S)} {a : H.outside} {p : M}

set_option maxHeartbeats 1500000 in
/-- Actual old-cut accumulation points on either face belong
to the old weak height read in the same normalized true room.
The sign is read by the original chronologies and does not
depend on the vertical previously used to meet the old cut. -/
theorem actualS1_normalized_weak_height_keeps_both_true_closure_face_contacts
    (Q : ActualS1OriginalNormalizedCornerWeakRoom H p a)
    (Sides : ActualS1RetainedOriginalSides H a) (x : SpaceModel) (gap : Q.lo x<Q.hi x)
    (ends : (x,Q.lo x)∈Q.U ∧ (x,Q.hi x)∈Q.U) (height : Q.lo x≤Q.f x ∧ Q.f x≤Q.hi x)
    (R : ∀ t∈Ioo (Q.lo x) (Q.hi x),∃ b : H.outside,
      b.val=(extChartAt STModel p).symm ((extChartAt STModel p p)+Q.A (t,x)) ∧
      (t<Q.f x→b∈Sides.past) ∧ (Q.f x<t→b∈Sides.future)) :
    let e := extChartAt STModel p
    let v := fun t=>e.symm (e p+Q.A (t,x))
    let K := closure ((Subtype.val : H.outside→M) '' H.cutComponent a)
    (v (Q.hi x)∈K→Q.f x=Q.hi x) ∧ (v (Q.lo x)∈K→Q.f x=Q.lo x) := by
  intro e v K
  have tags (b c : H.outside) (R : Chronological H.g H.timeDirection b.val c.val) :=
    H.actualS1_finite_original_timelike_pieces_preserve_both_cut_sides a Sides.past Sides.future
      Sides.past_open Sides.future_open Sides.disjoint Sides.cover Sides.clocks b c R
  have forward (b c : H.outside) (R : Chronological H.g H.timeDirection b.val c.val) :
      b∈Sides.future→c∈Sides.future := (tags b c R).1
  have backward (b c : H.outside) (R : Chronological H.g H.timeDirection b.val c.val) :
      c∈Sides.past→b∈Sides.past := (tags b c R).2
  have path (s t : ℝ) (S : s∈Icc (Q.lo x) (Q.hi x)) (T : t∈Icc (Q.lo x) (Q.hi x))
      (st : s<t) : Chronological H.g H.timeDirection (v s) (v t) := by
    apply Relation.TransGen.single
    apply H.actualS1_future_vertical_in_native_chart_is_actual_timelike_piece p Q.A (e p) x s t st
    intro u U
    have E : u∈Icc (Q.lo x) (Q.hi x) := ⟨S.1.trans U.1,U.2.trans T.2⟩
    have Z := Q.line x (Q.lo x) (Q.hi x) ends.1 ends.2 E
    exact ⟨Q.chart (x,u) Z,Q.V (x,u) Z⟩
  constructor
  · intro Z
    by_contra ne
    obtain ⟨t,L,U⟩ := exists_between (lt_of_le_of_ne height.2 ne)
    obtain ⟨b,E,_,F⟩ := R t ⟨height.1.trans_lt L,U⟩
    have T := path t (Q.hi x) ⟨height.1.trans L.le,U.le⟩ ⟨gap.le,le_rfl⟩ U
    have J : Chronological H.g H.timeDirection b.val (v (Q.hi x)) := E.symm ▸ T
    have P := (H.actualS1_original_timelike_rim_reads_closed_cut_side a Sides.past Sides.future
      Sides.past_cut Sides.future_cut Sides.cover forward backward (v (Q.hi x)) Z b).1 J
    exact Set.disjoint_left.mp Sides.disjoint P (F L)
  · intro Z
    by_contra ne
    obtain ⟨t,L,U⟩ := exists_between (lt_of_le_of_ne height.1 (Ne.symm ne))
    obtain ⟨b,E,P,_⟩ := R t ⟨L,U.trans_le height.2⟩
    have T := path (Q.lo x) t ⟨le_rfl,gap.le⟩ ⟨L.le,U.le.trans height.2⟩ L
    have J : Chronological H.g H.timeDirection (v (Q.lo x)) b.val := E.symm ▸ T
    have F := (H.actualS1_original_timelike_rim_reads_closed_cut_side a Sides.past Sides.future
      Sides.past_cut Sides.future_cut Sides.cover forward backward (v (Q.lo x)) Z b).2 J
    exact Set.disjoint_left.mp Sides.disjoint (P U) F

end ActualS1OriginalNormalizedCornerWeakRoom
end
end EMClassification
#print axioms EMClassification.ActualS1OriginalNormalizedCornerWeakRoom.actualS1_normalized_weak_height_keeps_both_true_closure_face_contacts
