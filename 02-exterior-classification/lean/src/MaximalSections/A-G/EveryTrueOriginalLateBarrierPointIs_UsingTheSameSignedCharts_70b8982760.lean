import C30RTod5TheActualOldMaximalSolutionKeepsTheSamePhysicalEndRadiusCapAndSwitchOnEveryLateOriginalDoubleR3

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {B Q T I E:Type*}[TopologicalSpace B][TopologicalSpace Q]
 [NormedAddCommGroup E][NormedSpace ℝ E]
 {d:B→ℝ}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d Q T E}
 {L:(ℝ×E)≃L[ℝ]SpaceModel}

set_option maxHeartbeats 0 in
/-- The genuinely installed comparison point belongs to its own
one of three physical regions. The two cutoff levels are included
in the same closed active band, and the artificial join has only
its own original pure cap, not a boundary condition. -/
theorem c30rTod5_each_original_filled_end_point_has_one_of_its_same_pure_cap_closed_active_or_unmodified_actual_chart_rooms
    (R:C30RTod5ActualSameTruncationShellRoster A L I)
    (i:I)(x:ActualFillingDouble d)(side:x.val.2∈R.side i):
    (d x.val.2<R.lo i ∧ ∃j,R.label j=i ∧ x∈R.physicalRoom (.cap j)) ∨
    (R.lo i≤d x.val.2 ∧ d x.val.2≤R.hi i ∧
      ∃j a,R.label j=i ∧ x∈R.physicalRoom (.switch j a)) ∨
    (R.hi i<d x.val.2 ∧ x.val.2∉R.baseClosed ∧ ∃a,x∈R.physicalRoom (.original a)) := by
  let C:=A.closedWrittenDoubleCover.repackNative L
  have core (pos:0<d x.val.2):
      ∃a:Bool×Q,x∈(C.chart (.inl a)).source:=by
    obtain ⟨p,hp⟩:=A.cover_pos x.val.2 pos
    have absr:=actualFillingDouble_abs_coordinate d A.dnonneg x
    have N:x.val.1≠0:=by
      intro h;rw [h,abs_zero] at absr
      exact pos.ne' absr.symm
    by_cases s:0<x.val.1
    · refine ⟨(true,p),?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (true,p))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (true,p))]
      exact ⟨hp,s⟩
    · refine ⟨(false,p),?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (false,p))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (false,p))]
      exact ⟨hp,lt_of_le_of_ne (le_of_not_gt s) N⟩
  by_cases h:d x.val.2≤R.hi i
  · obtain ⟨j,lab,J⟩:=R.nativeRoom i x.val.2 side (h.trans_lt (R.hiLtOpen i))
    have jx:x∈(C.chart (.inr j)).source:=by
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr j)).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inr j)]
      exact J
    by_cases L:d x.val.2<R.lo i
    · exact Or.inl ⟨L,j,lab,jx,lab.symm ▸ side,lab.symm ▸ L⟩
    · have p:0<d x.val.2:=(R.loPositive i).trans_le (le_of_not_gt L)
      obtain ⟨a,ha⟩:=core p
      refine Or.inr (Or.inl ⟨le_of_not_gt L,h,j,a,lab,jx,ha,?_⟩)
      rw [lab]
      exact ⟨side,by linarith only [R.loPositive i,le_of_not_gt L],h.trans_lt (R.hiLtOpen i)⟩
  · have past:R.hi i<d x.val.2:=lt_of_not_ge h
    have notB:x.val.2∉R.baseClosed:=by
      intro Bx
      obtain ⟨k,kx,kd⟩:=mem_iUnion.mp Bx
      by_cases e:i=k
      · apply h
        simpa only [←e] using kd
      · exact (Set.disjoint_left.mp (R.sideDisjoint e)) side kx
    have p:0<d x.val.2:=(((R.loPositive i).trans (R.loLtHi i))).trans past
    obtain ⟨a,ha⟩:=core p
    exact Or.inr (Or.inr ⟨past,notB,a,ha,notB⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_original_filled_end_point_has_one_of_its_same_pure_cap_closed_active_or_unmodified_actual_chart_rooms
