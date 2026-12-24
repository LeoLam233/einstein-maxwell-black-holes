import C30RTod5OneTrueFiniteCollarRosterCoversThePhysicalDoubleByOriginalSwitchAndCapRoomsR2
import C30RTod5BothActualRoundedEndPowerProfilesKeepTheTrueReferenceHeightAndTheUniformPhysicalRadiusBoundR2
import C30RTod5TheActualMarkedTruncationBuildsItsOwnClosedShellRosterFromTheFullPhysicalRadialGapR3

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {K E I J T:Type*}[TopologicalSpace K][NormedAddCommGroup E][NormedSpace ℝ E][Fintype T]
  {d:K→ℝ}{A:ActualFillingOriginalInteriorAndTerminalCharts d I J E}{L:(ℝ×E)≃L[ℝ]SpaceModel}

/-- Select the proper actual room from the true radius, so both
cutoff thresholds use the closed switch receipt, not a spurious
boundary condition of the height comparison. -/
theorem c30rTod5_every_actual_end_point_chooses_its_true_cap_closed_switch_or_strictly_unmodified_room_from_the_same_roster
    (W:C30RTod5ActualSameTruncationShellRoster A L T)
    (i:T)(x:ActualFillingDouble d)(inside:x.val.2∈W.side i):
    (d x.val.2<W.lo i→∃j,W.label j=i ∧ x∈W.physicalRoom (.cap j)) ∧
    (W.lo i≤d x.val.2→d x.val.2≤W.hi i→∃j a,W.label j=i ∧ x∈W.physicalRoom (.switch j a)) ∧
    (W.hi i<d x.val.2→∃a,x∈W.physicalRoom (.original a)):=by
  classical
  obtain ⟨R,hR⟩:=W.physicalRegions_cover_the_actual_double x
  have changeMark (j:J)(side:x.val.2∈W.side (W.label j)):W.label j=i:=by
    by_contra ne
    exact (disjoint_left.mp (W.sideDisjoint ne) side inside)
  have outside (h:W.hi i<d x.val.2):x.val.2∉W.baseClosed:=by
    intro Y
    obtain ⟨j,J,hJ⟩:=mem_iUnion.mp Y
    have eq:j=i:=by
      by_contra ne
      exact (disjoint_left.mp (W.sideDisjoint ne) J inside)
    exact not_le_of_gt h (eq ▸ hJ)
  cases R with
  | original a =>
    have above : W.hi i<d x.val.2:=lt_of_not_ge (fun dd=>hR.2 (mem_iUnion.mpr ⟨i,inside,dd⟩))
    refine ⟨fun h=>(not_lt_of_ge (W.loLtHi i).le (above.trans h)).elim,
      fun _ h=>(not_le_of_gt above h).elim,fun _=>⟨a,hR⟩⟩
  | cap j =>
    have eq:=changeMark j hR.2.1
    have r:d x.val.2<W.lo i:=eq ▸ hR.2.2
    refine ⟨fun _=>⟨j,eq,hR⟩,fun h _=>(not_le_of_gt r h).elim,?_⟩
    intro g
    exact (not_lt_of_ge (W.loLtHi i).le (g.trans r)).elim
  | switch j a =>
    have eq:=changeMark j hR.2.2.1
    refine ⟨?_,fun _ _=>⟨j,a,eq,hR⟩,fun h=>⟨a,hR.2.1,outside h⟩⟩
    intro h
    exact ⟨j,eq,hR.1,hR.2.2.1,eq.symm ▸ h⟩

/-- For the original inner end, the region selection uses the
clipped gap of the very same cut. At or beyond the lower
switch threshold the even profile is already in its exact
unrounded regime, including the lower closed boundary. -/
theorem c30rTod5_the_actual_plain_positive_radius_is_in_the_unrounded_height_germ_at_the_entire_genuine_transition_and_retained_side
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(c g ε:ℝ)
    (gp:0<g)(ep:0<ε)(E:ε=4*Real.exp (-c))
    (x:Q)(qx:x∈e.source)(deep:(e x).1≤c)
    (d:Q→ℝ)(read:d x=min 1 (max 0 (g*(Real.exp (-((e x).1))-Real.exp (-c)))))
    (inSwitch:g*ε/4≤d x):
    let r:=Real.exp (-((e x).1))
    ε/2≤r ∧ 3*ε/16<r-Real.exp (-c) ∧ 0<r := by
  intro r
  have hν:Real.exp (-c)=ε/4:=by linarith only [E]
  have nr:Real.exp (-c)≤r:=Real.exp_le_exp.mpr (neg_le_neg deep)
  have h:0≤g*(r-Real.exp (-c)):=mul_nonneg gp.le (sub_nonneg.mpr nr)
  change d x=min 1 (max 0 (g*(r-Real.exp (-c)))) at read
  rw [max_eq_right h] at read
  have gap:g*(ε/4)≤g*(r-Real.exp (-c)):=by
    have p:=inSwitch.trans (read.trans_le (min_le_right _ _))
    convert p using 1 <;> ring
  have gap':ε/4≤r-Real.exp (-c):=le_of_mul_le_mul_left gap gp
  exact ⟨by linarith only [gap',hν],(by linarith only [ep, gap']),Real.exp_pos _⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_actual_end_point_chooses_its_true_cap_closed_switch_or_strictly_unmodified_room_from_the_same_roster
#print axioms EMClassification.Tod4.c30rTod5_the_actual_plain_positive_radius_is_in_the_unrounded_height_germ_at_the_entire_genuine_transition_and_retained_side
