import TOD2_FORWARD_KN_ACTUAL_A_TRUE_SPATIAL_NORMAL_RECHART_LIFTS_WITH_UNCHANGED_ORIGINAL_TIME_AND_PULLS_THE_WHOLE_STATIC_METRIC_AND_THE_PHYSICAL_ELECTRIC_WEDGE_M52
import TOD2_NORM_ACTUAL_EINSTEINMAXWELL_OPEN_GERM_R3

/-! A real smooth three-chart, lifted without changing the clock,
transports the *same* source Einstein equation and electric wedge.
The h-normal chart used downstream need not be a previously marked
stationary chart. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci ChartCovariance PairedGeometry
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7700000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_registered_static_spatial_normal_pull_keeps_the_whole_original_Einstein_equation_and_the_actual_negative_two_form
    (Ω V:Set E) (o:IsOpen Ω) (v:IsOpen V) (G B:Cov2) (N u:SpaceModel→ℝ) (h:SpatialCov2)
    (f:SpaceModel→SpaceModel) (fc:ContDiff ℝ ∞ f)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun y=>G y i j) Ω) (sy:∀y,(G y).transpose=G y)
    (ng:∀y∈Ω,(G y).det<0) (gm:EqOn G (actualRecoveryStaticWritten (fun q=>N q^2) h) Ω):
    let L:=knActualPhysicalStaticLift f
    let J:=SpatialChartCovariance.actualChartJacobian f
    let k:=SpatialChartCovariance.actualCoordinatePull f h
    let P:=actualRecoveryStaticWritten (fun q=>N (f q)^2) k
    let A:=ChartCovariance.actualCoordinatePull L B
    MapsTo L V Ω → (∀z∈V,IsUnit (J (actualRecoveryProductSpace z)).det) →
    ∀x∈V,let q:=actualRecoveryProductSpace x
      DifferentiableAt ℝ u (f q) →
      B (L x)=actualRecoveryStaticElectricSlots (-(N (f q))) (actualRecoveryLogDifferentialAxis u (f q)) →
      (∀i j,ricci G (L x) i j=2*emStress G B (L x) i j) →
      A x=actualRecoveryStaticElectricSlots (-(N (f q))) (actualRecoveryLogDifferentialAxis (u∘f) q) ∧
      ∀i j,ricci P x i j=2*emStress P A x i j:=by
  intro L J k P A into uj x hx q ud field ein
  have sf:ContDiff ℝ ∞ L:=
    ((axisRead (0:Ix4)).contDiff.smul (contDiff_const (c:=eAxis 0))).add (restSpatialToSpaceTime.contDiff.comp (fc.comp actualRecoveryProductSpace.contDiff))
  have wire (z:E):=kn_actual_the_true_spatial_chart_lift_fixes_the_time_and_its_jacobian_carries_exactly_the_same_spatial_chart_matrix f z (fc.differentiable (by simp) _)
  have eqj (z:E):ChartCovariance.actualChartJacobian L z=knActualPhysicalStaticLiftMatrix (J (actualRecoveryProductSpace z)):=(wire z).2.2.1
  have psp (z:E):actualRecoveryProductSpace (L z)=f (actualRecoveryProductSpace z):=(wire z).2.1
  have unit (z:E) (hz:z∈V):IsUnit (ChartCovariance.actualChartJacobian L z).det:=by
    rw [(wire z).2.2.2];exact uj z hz
  have metric:EqOn (ChartCovariance.actualCoordinatePull L G) P V:=by
    intro z hz
    let v₀:=actualRecoveryProductSpace z
    let C:=knActualPhysicalStaticLiftMatrix (J v₀)
    change (ChartCovariance.actualChartJacobian L z).transpose*G (L z)*ChartCovariance.actualChartJacobian L z=_
    rw [gm (into hz),eqj z]
    change C.transpose*actualRecoveryStaticBlock (N (actualRecoveryProductSpace (L z))^2) (h (actualRecoveryProductSpace (L z)))*C=actualRecoveryStaticBlock (N (f v₀)^2) (k v₀)
    rw [psp z]
    exact (kn_actual_the_whole_static_metric_and_electric_field_pull_by_the_same_true_block_jacobian (J v₀) (h (f v₀)) (N (f v₀)) (actualRecoveryLogDifferentialAxis u (f v₀))).1
  have cov:actualRecoveryLogDifferentialAxis (u∘f) q=(J q).transpose *ᵥ actualRecoveryLogDifferentialAxis u (f q):=by
    funext i
    exact SpatialChartCovariance.actual_scalarChartPartial_comp f u q i (fc.differentiable (by simp) _) ud
  constructor
  · change (ChartCovariance.actualChartJacobian L x).transpose*(B (L x))*ChartCovariance.actualChartJacobian L x=_
    rw [field,eqj x,cov]
    exact (kn_actual_the_whole_static_metric_and_electric_field_pull_by_the_same_true_block_jacobian (J q) (h (f q)) (N (f q)) (actualRecoveryLogDifferentialAxis u (f q))).2
  · intro i j
    have eq:=actual_Einstein_pull_without_orientation G B L V Ω v o sf.contDiffOn into unit gs sy ng x hx ein i j
    rw [norm_actual_Ricci_congr_open_same_metric V v _ P metric x hx i j] at eq
    rw [eq]
    simp only [emStress,raiseTwo,metric hx,A]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_registered_static_spatial_normal_pull_keeps_the_whole_original_Einstein_equation_and_the_actual_negative_two_form
