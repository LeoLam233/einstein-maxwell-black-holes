import integration_tod3.StationaryActualOriginalChartProduction
import integration_tod3.StationaryLocalPhysicalMaxwell
import TOD4_EMSTRESS_MATRIX_COVARIANCE_R2
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "E" => SpaceTimeModel

theorem kn_actual_identifying_the_whole_Maxwell_tensor_on_the_actual_open_chart_transports_its_closed_self_dual_stress_and_Killing_equations_to_the_identical_native_field
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F B H:E→Two)
    (P:ActualOriginalRotationChart Ω g Er Φ F H) (eq:EqOn B F Ω):
    ActualOriginalRotationChart Ω g Er Φ B H:=by
  have real (z:E) (hz:z∈Ω):readRealTwo B z=readRealTwo F z:=congrArg complexReMatrix (eq hz)
  have imag (z:E) (hz:z∈Ω):readImagTwo B z=readImagTwo F z:=congrArg complexImMatrix (eq hz)
  refine { P with
    FSmooth:=fun i j=>(P.FSmooth i j).congr (fun z hz=>congrArg (fun T:Two=>T i j) (eq hz))
    Fskew:=fun z hz=>(eq hz).symm ▸ P.Fskew z hz
    Fdual:=?_
    Fclosed:=?_
    Fcontract:=?_
    correctedKilling:=?_
    Einstein:=?_ }
  · intro z hz
    constructor
    · calc
        _=hodgeTwo g (readRealTwo F) z:=actual_hodge_point_congr g _ _ z (real z hz)
        _=_:=(P.Fdual z hz).1.trans (imag z hz).symm
    · calc
        _=hodgeTwo g (readImagTwo F) z:=actual_hodge_point_congr g _ _ z (imag z hz)
        _=_:=(P.Fdual z hz).2.trans (congrArg (fun L:FourMatrix=> -L) (real z hz).symm)
  · intro z hz
    have germ:B=ᶠ[𝓝 z]F:=(P.ernst.isOpen.eventually_mem hz).mono fun _ h=>eq h
    rw [actual_dChartTwo_congr germ];exact P.Fclosed z hz
  · intro z hz;rw [eq hz];exact P.Fcontract z hz
  · intro z hz i j;rw [eq hz];exact P.correctedKilling z hz i j
  · intro z hz i j
    rw [P.Einstein z hz i j,←emStressPointMatrix_is_actual,←emStressPointMatrix_is_actual,real z hz]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_identifying_the_whole_Maxwell_tensor_on_the_actual_open_chart_transports_its_closed_self_dual_stress_and_Killing_equations_to_the_identical_native_field
