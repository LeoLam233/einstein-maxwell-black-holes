import C30RTod5OneTrueFiniteCollarRosterCoversThePhysicalDoubleByOriginalSwitchAndCapRoomsR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Q E I J N:Type*}[TopologicalSpace Q][NormedAddCommGroup E][NormedSpace ℝ E][Fintype N]
  {d:Q→ℝ}{A:ActualFillingOriginalInteriorAndTerminalCharts d I J E}
  {L:(ℝ×E)≃L[ℝ]SpaceModel}

/-- The real finite double uses its own original coordinate chart
as soon as the point is past the complete cutoff. At or below
that cutoff one may keep any chosen genuine angular terminal
chart. In particular the local cap and switch witnesses need
not be reselected after proving physical field estimates there. -/
theorem C30RTod5ActualSameTruncationShellRoster.the_actual_signed_distance_chooses_both_true_cutoff_endpoints_in_the_same_native_terminal_room
    (R:C30RTod5ActualSameTruncationShellRoster A L N)
    (x:ActualFillingDouble d)(l:N)(side:x.val.2∈R.side l):
    let C:=A.closedWrittenDoubleCover.repackNative L
    (R.hi l<d x.val.2 → ∃ p,x∈R.physicalRoom (.original p)) ∧
    (∀j,R.label j=l → x∈(C.chart (.inr j)).source →
      (d x.val.2<R.lo l → x∈R.physicalRoom (.cap j)) ∧
      (R.lo l≤d x.val.2 → d x.val.2≤R.hi l → ∃p,x∈R.physicalRoom (.switch j p))) :=by
  intro C
  have original(t:0<d x.val.2):∃p:Bool×I,x∈(C.chart (.inl p)).source:=by
    obtain ⟨i,ip⟩:=A.cover_pos x.val.2 t
    have eq:=actualFillingDouble_abs_coordinate d A.dnonneg x
    have nz:x.val.1≠0:=by intro h;rw [h,abs_zero] at eq;exact t.ne' eq.symm
    rcases lt_or_gt_of_ne nz with u|u
    · refine ⟨(false,i),?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (false,i))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (false,i))]
      exact ⟨ip,u⟩
    · refine ⟨(true,i),?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (true,i))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (true,i))]
      exact ⟨ip,u⟩
  have hh:0<R.hi l:=(R.loPositive l).trans (R.loLtHi l)
  constructor
  · intro h
    obtain ⟨p,P⟩:=original (hh.trans h)
    refine ⟨p,P,?_⟩
    intro X
    obtain ⟨k,ks,kr⟩:=mem_iUnion.mp X
    have el:k=l:=by
      by_contra! neq
      exact Set.disjoint_left.mp (R.sideDisjoint neq) ks side
    rw [el] at kr
    exact h.not_ge kr
  · intro j jl hs
    have hj:x.val.2∈R.side (R.label j):=jl.symm ▸ side
    refine ⟨fun h=>⟨hs,hj,jl.symm ▸ h⟩,?_⟩
    intro lo hi
    obtain ⟨p,P⟩:=original ((R.loPositive l).trans_le lo)
    have low:R.lo (R.label j)/2<d x.val.2:=by rw [jl];linarith only [lo,R.loPositive l]
    have high:d x.val.2<R.hiOpen (R.label j):=by rw [jl];exact hi.trans_lt (R.hiLtOpen l)
    exact ⟨p,hs,P,hj,low,high⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5ActualSameTruncationShellRoster.the_actual_signed_distance_chooses_both_true_cutoff_endpoints_in_the_same_native_terminal_room
