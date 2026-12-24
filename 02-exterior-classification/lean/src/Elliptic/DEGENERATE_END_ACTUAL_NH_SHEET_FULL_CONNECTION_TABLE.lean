import TOD4_DEGENERATE_END_ACTUAL_NH_SHEET_TRUE_FIRST_JET_R2

/-! All 64 on-sheet true connection slots in the same stationary
near-horizon GNC. The only mixed terms that survive are the
two opposite h halves and the true raised time/radial half. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHScreenRaisedH
    (h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i : Fin 2) : ℝ :=
  actualNHScreenInverse a b c x i 0*h₁ x+actualNHScreenInverse a b c x i 1*h₂ x

def actualNHHorizonConnectionTable
    (h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : Ix4→Matrix Ix4 Ix4 ℝ :=
  let p := h₁ x/2
  let q := h₂ x/2
  let H := fun i=>actualNHScreenRaisedH h₁ h₂ a b c x i/2
  let F := actualNHScreenChristoffel a b c x
  ![!![0,0,-p,-q;0,0,0,0;-p,0,0,0;-q,0,0,0],
    !![0,0,0,0;0,0,p,q;0,p,0,0;0,q,0,0],
    !![0,H 0,0,0;H 0,0,0,0;0,0,F 0 0 0,F 0 0 1;0,0,F 0 1 0,F 0 1 1],
    !![0,H 1,0,0;H 1,0,0,0;0,0,F 1 0 0,F 1 0 1;0,0,F 1 1 0,F 1 1 1]]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2450000 in
theorem actualNH_true_horizon_connection_table
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (r : axisRead 1 x=0) (d : gncScreenDet (a x) (b x) (c x)≠0)
    (D₀ : DifferentiableAt ℝ ellV x) (D₁ : DifferentiableAt ℝ h₁ x) (D₂ : DifferentiableAt ℝ h₂ x)
    (aT : chartPartial a x 0=0) (bT : chartPartial b x 0=0) (cT : chartPartial c x 0=0)
    (aR : chartPartial a x 1=0) (bR : chartPartial b x 1=0) (cR : chartPartial c x 1=0)
    (k i j : Ix4) :
    christoffel (actualNHTailMetric ellV h₁ h₂ a b c) x k i j=
      actualNHHorizonConnectionTable h₁ h₂ a b c x k i j := by
  have I := actualNH_same_horizon_inverse_removes_radial_mixed_screen_slots ellV h₁ h₂ a b c x r d
  have D := actualNH_same_horizon_metric_all_first_slots ellV h₁ h₂ a b c x r D₀ D₁ D₂
  unfold christoffel
  rw [I]
  simp only [D,Fin.sum_univ_four]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [actualNHHorizonMetricFirstJet,actualNHHorizonConnectionTable,actualNHScreenRaisedH,
      actualNHScreenChristoffel,actualNHScreenInverse,actualNHActualScreenLowerConnection,actualNHScreenIx,
      actualNHScreenCov,gncInvMat,Fin.sum_univ_two,aT,bT,cT,aR,bR,cR] <;> ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_true_horizon_connection_table