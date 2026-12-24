import TOD2_FORWARD_KN_ACTUAL_THE_LOCAL_TRUE_ELECTROVAC_PRIMITIVE_AND_THE_PRESCRIBED_NATIVE_SECTION_HAVE_IDENTICAL_FOUR_BY_FOUR_METRIC_GERMS_IN_THE_A_HFEE4BCF651_M93
import integration_tod3.PairedFluxActualKillingLapseDerivative
import integration_tod3.StationaryActualRankJointGeometry
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRotation StationaryRicci StationaryTransform ChartCovariance SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_the_centered_horizontal_section_and_a_true_electrovac_room_have_different_Killing_exteriors_by_exactly_their_common_time_square_times_the_same_vertical_bracket_in_every_covariant_slot
    (G V:Cov2) (b:E→V4) (x:E) (null:b x=0)
    (reg:∀i,DifferentiableAt ℝ (fun z=>b z i) x)
    (vg:∀i,DifferentiableAt ℝ (fun z=>V z 0 i) x)
    (time:∀ᶠ z in 𝓝 x,knActualShiftedHorizontalBasis b 0 z=eAxis 0)
    (met:∀i,(fun z=>chartB V z (knActualShiftedHorizontalBasis b 0 z) (knActualShiftedHorizontalBasis b i z))=ᶠ[𝓝 x](fun z=>G z 0 i)):
    let Y:=fun _:E=>eAxis 0
    ∀i j,writtenKillingTwo G Y x i j=writtenKillingTwo V Y x i j+G x 0 0*realExteriorChart b x i j:=by
  intro Y
  have germ(i:Ix4):(fun z=>G z 0 i)=ᶠ[𝓝 x](fun z=>V z 0 i+b z i*V z 0 0):=by
    filter_upwards [time,met i] with z h0 hm
    rw [←hm,h0,knActualShiftedHorizontalBasis]
    simp only [map_add,map_smul,smul_eq_mul,chartB_axes]
  have same:G x 0 0=V x 0 0:=by
    have v:=(germ 0).self_of_nhds
    change G x 0 0=V x 0 0+b x 0*V x 0 0 at v
    rw [null] at v;simpa using v
  have row(i j:Ix4):chartPartial (fun z=>G z 0 j) x i=chartPartial (fun z=>V z 0 j) x i+(V x 0 0)*chartPartial (fun z=>b z j) x i:=by
    have d:=(vg j).hasFDerivAt.add ((reg j).hasFDerivAt.mul (vg 0).hasFDerivAt)
    change fderiv ℝ (fun z=>G z 0 j) x (eAxis i)=_
    rw [(germ j).fderiv_eq]
    change (fderiv ℝ ((fun z=>V z 0 j)+(fun z=>b z j)*(fun z=>V z 0 0)) x) (eAxis i)=_
    rw [d.fderiv]
    change chartPartial (fun z=>V z 0 j) x i+(b x j*chartPartial (fun z=>V z 0 0) x i+(V x 0 0)*chartPartial (fun z=>b z j) x i)=_
    rw [null];simp
  have op (A:Cov2):writtenKillingTwo A Y=realExteriorChart (fun z i=>A z 0 i):=by
    have val:writtenKillingOne A Y=fun z i=>A z 0 i:=by funext z i;exact chartB_axes A z 0 i
    unfold writtenKillingTwo;rw [val];rfl
  intro i j
  rw [op,op,same]
  change chartPartial (fun z=>G z 0 j) x i-chartPartial (fun z=>G z 0 i) x j=_ 
  rw [row,row]
  unfold realExteriorChart;ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_centered_horizontal_section_and_a_true_electrovac_room_have_different_Killing_exteriors_by_exactly_their_common_time_square_times_the_same_vertical_bracket_in_every_covariant_slot
