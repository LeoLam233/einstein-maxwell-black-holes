import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_original_remote_timelike_line_forces_all_late_stationary_translates_of_any_visible_physical_event_to_be_strictly_beyond_any_fixed_original_DOC_event_in_the_correct_direction
    (H:ClassificationInput (M:=M) (S:=S))(p:H.outside)(q:M)(b:Bool)
    (vis:q∈if b then chronoFuture H.g H.timeDirection H.saturatedEnd else chronoPast H.g H.timeDirection H.saturatedEnd):
    ∃A:ℝ,∀s:ℝ,A<s→if b then Chronological H.g H.timeDirection p.val (H.flow.eval s q)
      else Chronological H.g H.timeDirection (H.flow.eval (-s) q) p.val:=by
  obtain ⟨x,hx⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  let z:=H.selectedEnd.ι x
  let line:=fun t:ℝ=>H.flow.eval t z
  have ze:z∈endTail H.selectedEnd.ι H.R:=⟨x,hx,rfl⟩
  have order{a c:ℝ}(lt:a<c):Chronological H.g H.timeDirection (line a) (line c):=actualStationaryLine_chronological H.g H.timeDirection H.flow H.T H.complete_generator z (H.futureGeneratorOnOriginalTailOrbit ze) lt
  obtain ⟨_,_,_,connect⟩:=H.horizon_actual_fixed_line_barrier_and_communication x hx
  obtain ⟨past,fut⟩:=H.chronoOriginalTail_eq_sameLine x hx
  cases h:b
  · have hq:q∈chronoPast H.g H.timeDirection (Set.range line):=by
      rw [←past];change q∈chronoPast H.g H.timeDirection H.saturatedEnd
      simpa only [h,Bool.false_eq_true,ite_false] using vis
    obtain ⟨_,⟨a,rfl⟩,qa⟩:=hq
    obtain ⟨c,cp⟩:=(connect p.val p.property).1
    refine ⟨a-c,fun s hs=>?_⟩
    have step:=H.stationary_chronological (-s) qa
    have trans:H.flow.eval (-s) (line a)=line (a-s):=by change H.flow.eval (-s) (H.flow.eval a z)=H.flow.eval (a-s) z;rw [←H.flow.add];congr 1;ring
    rw [trans] at step
    exact (step.trans (order (show a-s<c by linarith))).trans cp
  · have hq:q∈chronoFuture H.g H.timeDirection (Set.range line):=by
      rw [←fut];change q∈chronoFuture H.g H.timeDirection H.saturatedEnd
      simpa only [h,ite_true] using vis
    obtain ⟨_,⟨a,rfl⟩,aq⟩:=hq
    obtain ⟨c,pc⟩:=(connect p.val p.property).2
    refine ⟨c-a,fun s hs=>?_⟩
    have step:=H.stationary_chronological s aq
    have trans:H.flow.eval s (line a)=line (s+a):=(H.flow.add s a z).symm
    rw [trans] at step
    exact (pc.trans (order (show c<s+a by linarith))).trans step
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_remote_timelike_line_forces_all_late_stationary_translates_of_any_visible_physical_event_to_be_strictly_beyond_any_fixed_original_DOC_event_in_the_correct_direction
