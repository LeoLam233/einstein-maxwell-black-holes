import TOD2_CORNER_GNC_ACTUAL_ORIGINAL_TRANSVERSE_ROOM_OVERLAP_R5

/-! A transverse ray may visit many genuine physical charts.  Its
launch at A>0 is a real point of the corresponding ordinary horizon
sheet, but the later A=B=0 corner may not be a spacetime point.
True metric isometry on the positive side and local smoothness of the
old metric suffice to transport the affine geodesic through every
changing germ, including its launch-axis limit. -/
namespace EMClassification.WedgeEdge
open Set Filter Function GeodesicPath ClassificationInput
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem gnc_actual_local_metric_room_transports_the_very_same_physical_spray
    (H:ClassificationInput (M:=M) (S:=S)) {G:Cov2} {O:Set E}
    (B:ActualCompletedTransverseRoom H G O) (x:E) (xO:x∈O) (xQ:x∈closure B.positive) :
    ConnectionMap G (coordTensor H.g B.p) B.f x := by
  let W:=coordTensor H.g B.p
  let c:=extChartAt STModel B.p
  have gp (z:E) (zO:z∈O):MetricConnectionAt W (B.f z):=
    actualMetricConnectionAt H.g H.g_smooth H.lorentz B.p _ (B.intoSource zO)
  have gj (z:E) (zO:z∈O):MetricJetAt W (B.f z)∧(W (B.f z)).det≠0:=
    ⟨actualMetricJetAt H.g H.g_smooth B.p _ (B.intoSource zO),
      actualWrittenMetric_det_ne_zero H.g H.lorentz B.p _ (B.intoSource zO)⟩
  have nd (z:E) (zQ:z∈B.positive) (u v:E)
      (h:∀w,chartB W (B.f z) w u=chartB W (B.f z) w v):u=v:=by
    have h₀:=B.intoSource (B.posSub zQ)
    apply H.chartNondegenerate B.p (c.map_target h₀)
    intro w
    rw [c.right_inv h₀]
    exact h _
  exact gnc_actual_connection_closed_side_from_same_open_metric B.openO B.posOpen B.posSub B.smooth
    B.lc gp B.reg gj B.onto nd B.exactPull xO xQ

structure ActualTransverseRayInChangingPhysicalCharts (H:ClassificationInput (M:=M) (S:=S)) where
  G:Cov2
  O:Set E
  p:E
  A:ActualChartIVP G O p
  u:GeodesicState
  available:u∈A.domain
  physical:ℝ→M×E
  localRoom:∀t∈Icc (0:ℝ) 1,∃V:Set E,∃B:ActualCompletedTransverseRoom H G V,
    (A.unitArc u t).1∈V ∧ (A.unitArc u t).1∈closure B.positive ∧
    physical=ᶠ[𝓝 t] B.launch∘A.unitArc u

theorem gnc_actual_changing_physical_rooms_give_one_original_unit_flight
    (H:ClassificationInput (M:=M) (S:=S)) (v:ActualTransverseRayInChangingPhysicalCharts H) :
    H.Flight 1 (v.physical 0) (v.physical 1) := by
  refine ⟨zero_le_one,v.physical,rfl,rfl,?_⟩
  intro t T
  obtain ⟨V,B,inV,side,eq⟩:=v.localRoom t T
  have T':t∈Icc (-1:ℝ) 1:=⟨(by norm_num:(-1:ℝ)≤0).trans T.1,T.2⟩
  have ray:=(v.A.unitArc_true v.available t T').2
  let z:=(v.A.unitArc v.u t).1
  have fs:ContDiffAt ℝ (1+1) B.f z:=((B.smooth _ inV).contDiffAt (B.openO.mem_nhds inV)).of_le (by simp)
  have J:=stateMap_jet fs ray rfl
  have conn:=gnc_actual_local_metric_room_transports_the_very_same_physical_spray H B z inV side
  rw [ConnectionMap.spray conn] at J
  exact (H.geoAt_out (B.intoSource inV) J).congr eq

theorem gnc_actual_two_transverse_flights_have_the_same_original_endpoint_and_velocity
    (H:ClassificationInput (M:=M) (S:=S)) (u v:ActualTransverseRayInChangingPhysicalCharts H)
    (same:u.physical 0=v.physical 0) : u.physical 1=v.physical 1 := by
  have F:=gnc_actual_changing_physical_rooms_give_one_original_unit_flight H u
  have G:=gnc_actual_changing_physical_rooms_give_one_original_unit_flight H v
  exact F.right (same.symm ▸ G)
end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_local_metric_room_transports_the_very_same_physical_spray
#print axioms EMClassification.WedgeEdge.gnc_actual_changing_physical_rooms_give_one_original_unit_flight
#print axioms EMClassification.WedgeEdge.gnc_actual_two_transverse_flights_have_the_same_original_endpoint_and_velocity
