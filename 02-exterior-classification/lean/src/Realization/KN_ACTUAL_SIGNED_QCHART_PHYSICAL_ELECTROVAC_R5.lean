import TOD2_REALIZATION_KN_COMPLETE_WRITTEN_OFF_AXIS_DYONIC_R9
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_METRIC_PULL_R5
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_ELECTRIC_PULL_R4
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_ROOT_EQUATIONS
import TOD2_REALIZATION_ACTUAL_ELECTROVAC_OPEN_GERM_REWRITE
import integration_tod3.StationaryActualCoordinateEM

/-! Same actual signed q metric/electric field on both sides of the
genuine simple/double root by true chart covariance and analytic continuation. -/
namespace EMClassification.KNConverse
open Set EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_signed_Q_true_electrovac_on_exterior
    (P:Parameters) (ε:ℝ) (he:ε^2=1) (x:SpaceTimeModel)
    (hx:x∈actualKNPositiveOrientationBox (outer P)) :
    EinsteinMaxwellAt (knOriginalSignedQMetric P ε) (knOriginalWrittenElectricField P) x := by
  let O := actualKNPositiveOrientationBox (outer P)
  let f := originalKNSignedToBL P ε
  let g := actualKNWrittenMetric P
  let F := knOriginalWrittenElectricField P
  have Op := (kn_off_axis_actual_box_open_and_convex (outer P)).1
  have FE : EqOn (readRealTwo (actualKNWrittenEM P)) F O :=
    fun y hy=>kn_original_written_pencil_real_is_electric_curvature P y hy
  have Gs (i j:Ix4) : ContDiffOn ℝ ∞ (fun y=>g y i j) O :=
    kn_offshell_actual_written_metric_smooth P i j
  have Fs (i j:Ix4) : ContDiffOn ℝ ∞ (fun y=>F y i j) O := by
    intro y hy
    exact (kn_actual_signed_Q_electric_Faraday_analytic P y
      (kn_offshell_actual_written_exterior_positivity P y hy).1 i j).contDiffAt.contDiffWithinAt
  have Fa (y:SpaceTimeModel) (_:y∈O) : (F y).transpose= -F y := by
    ext i j
    change chartPartial (fun z=>knOriginalWrittenElectricPotential P z i) y j-
      chartPartial (fun z=>knOriginalWrittenElectricPotential P z j) y i= -
      (chartPartial (fun z=>knOriginalWrittenElectricPotential P z j) y i-
        chartPartial (fun z=>knOriginalWrittenElectricPotential P z i) y j)
    ring
  have EG (y:SpaceTimeModel) (hy:y∈O) : EinsteinMaxwellAt g F y :=
    (converse_actual_electrovac_rewrites_same_open_overlap g (readRealTwo (actualKNWrittenEM P)) g F
      O Op (fun _ _=>rfl) FE y hy).1 (kn_original_actual_electrovac_for_every_physical_mass P y hy)
  have R := actual_EinsteinMaxwell_pull_written_chart g F f O O Op Op
    (kn_actual_signed_BL_transition_smoothOn P ε) (kn_actual_signed_BL_transition_maps_same_exterior P ε)
    (fun y hy=>by rw [kn_actual_signed_BL_transition_determinant_one P ε y hy.1];norm_num)
    Gs Fs (kn_offshell_actual_written_metric_symm P) Fa
    (fun y hy=>(kn_offshell_actual_written_metric_lorentz P y hy).1) EG x hx
  exact (converse_actual_electrovac_rewrites_same_open_overlap _ _ _ _ O Op
    (fun y hy=>kn_actual_signed_Q_metric_is_true_BL_pull P ε he y hy)
    (fun y hy=>kn_actual_signed_Q_electric_field_is_true_BL_pull P ε y hy) x hx).1 R

theorem kn_actual_signed_Q_true_electrovac_through_root
    (P:Parameters) (ε:ℝ) (he:ε^2=1) (x:SpaceTimeModel) (ρ:ℝ)
    (ρ0:0<ρ) (ρp:ρ<outer P)
    (root:axisRead 1 x=outer P) (S:0<1-(axisRead 2 x)^2) :
    ∀ r∈Ioo (-ρ) ρ,
      EinsteinMaxwellAt (knOriginalSignedQMetric P ε) (knOriginalWrittenElectricField P)
        (knActualSignedQRootLine x r) :=
  kn_actual_signed_Q_same_physical_equations_continue_through_root P ε he x ρ ρ0 ρp root S
    (fun z hz=>kn_actual_signed_Q_true_electrovac_on_exterior P ε he z hz)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_true_electrovac_on_exterior
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_true_electrovac_through_root
