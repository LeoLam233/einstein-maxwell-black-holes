import TOD2_FORWARD_KN_ACTUAL_NATIVE_ANGULAR_KILLING_AREA_HAS_A_GENUINE_POTENTIAL_IN_EVERY_OPEN_CONVEX_HORIZON_ROOM_AND_ITS_EXTREMA_ARE_ZEROS_M47

/-! No independent primitive, divergence or area coefficient on a
horizon two-chart.  The physical two-metric, its genuine Killing field
and their ordinary first derivatives produce the potential. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "A₂" => EuclideanSpace ℝ (Fin 2)

structure KNActualHorizonAngularKillingRoom (U:Set A₂) where
  E:A₂→ℝ
  F:A₂→ℝ
  G:A₂→ℝ
  u:A₂→ℝ
  v:A₂→ℝ
  good:∀z∈U,0<E z*G z-(F z)^2
  ed:DifferentiableOn ℝ E U
  fd:DifferentiableOn ℝ F U
  gd:DifferentiableOn ℝ G U
  ud:DifferentiableOn ℝ u U
  vd:DifferentiableOn ℝ v U
  killing:∀z∈U,
    let p:=fun f i=>knActualAngularPartial f z i
    u z*p E 0+v z*p E 1+2*(E z*p u 0+F z*p v 0)=0 ∧
    u z*p F 0+v z*p F 1+F z*p u 0+G z*p v 0+E z*p u 1+F z*p v 1=0 ∧
    u z*p G 0+v z*p G 1+2*(F z*p u 1+G z*p v 1)=0

def knActualHorizonRoomArea {U:Set A₂} (R:KNActualHorizonAngularKillingRoom U) (z:A₂):ℝ:=
  Real.sqrt (R.E z*R.G z-R.F z*R.F z)
def knActualHorizonRoomAreaCovector {U:Set A₂} (R:KNActualHorizonAngularKillingRoom U) (z:A₂):A₂→L[ℝ]ℝ:=
  knActualAngularAreaRow (-(knActualHorizonRoomArea R z*R.v z)) (knActualHorizonRoomArea R z*R.u z)

theorem kn_actual_the_measured_nonround_metric_and_its_own_angular_Killing_field_construct_a_genuine_area_potential_in_their_original_convex_room
    {U:Set A₂} (op:IsOpen U) (cv:Convex ℝ U) (R:KNActualHorizonAngularKillingRoom U):
    ∃F:A₂→ℝ,∀z∈U,HasFDerivAt F (knActualHorizonRoomAreaCovector R z) z:=by
  let A:=knActualHorizonRoomArea R
  have D (z:A₂) (hz:z∈U):0<R.E z*R.G z-R.F z*R.F z:=by simpa only [pow_two] using R.good z hz
  have SD:DifferentiableOn ℝ A U:=by
    intro z hz
    have e: DifferentiableAt ℝ (fun y=>R.E y*R.G y-R.F y*R.F y) z:=
      ((((R.ed.mul R.gd).sub (R.fd.mul R.fd)) z hz).differentiableAt (op.mem_nhds hz))
    exact (e.sqrt (D z hz).ne').differentiableWithinAt
  apply kn_actual_two_dimensional_axis_curl_constructs_a_genuine_potential_on_the_native_angular_room
    (fun z=> -(A z*R.v z)) (fun z=>A z*R.u z) U op cv (SD.mul R.vd).neg (SD.mul R.ud)
  intro z hz
  have reg (f:A₂→ℝ) (fd:DifferentiableOn ℝ f U):DifferentiableAt ℝ f z:=(fd z hz).differentiableAt (op.mem_nhds hz)
  obtain ⟨s,t,v⟩:=R.killing z hz
  exact kn_actual_the_native_area_contraction_of_the_genuine_angular_Killing_field_is_closed_on_an_arbitrary_spacelike_horizon_two_chart
    R.E R.F R.G R.u R.v z (reg _ R.ed) (reg _ R.fd) (reg _ R.gd) (reg _ R.ud) (reg _ R.vd) (D z hz) s t v

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_measured_nonround_metric_and_its_own_angular_Killing_field_construct_a_genuine_area_potential_in_their_original_convex_room
