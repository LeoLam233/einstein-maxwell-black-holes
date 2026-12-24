import integration_tod3.StationaryActualOriginalChartProduction
import integration_tod3.RecoveryActualVanishingTrueSpinCostInThePhysicalNativeRotatedChartForcesTheOriginalForwardSection
import integration_tod3.RecoveryActualPredevelopmentInversePhaseIsTheOriginalPhysicalMaxwellTensor
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns
    {H:ClassificationInput (M:=M) (S:=S)} {p:H.outside} (W:ActualAffinePhysicalBox H p)
    (B:MetricField M) (y:E) (hy:y∈W.dom):
    W.pullOriginal B y=restMassActualNativeSpacetimeTensorPull (fun z=>(W.read z).val) B y:=by
  have smooth:ContMDiffOn STModel STModel ∞ (fun z=>(W.read z).val) W.dom:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn W.smooth
  exact (rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient (fun z=>(W.read z).val) B y p.val
    (smooth.contMDiffAt (W.dom_open.mem_nhds hy)) (W.physical y hy)).symm

theorem kn_actual_every_complex_phase_has_as_its_two_real_native_fields_the_actual_rotated_Maxwell_tensor_and_the_true_metric_Hodge_of_that_very_tensor
    {H:ClassificationInput (M:=M) (S:=S)} {p:H.outside} (W:ActualAffinePhysicalBox H p)
    (o:ActualOrientationOn H.outside)
    (orient:∀y∈W.dom,0<o.sign p.val (W.coordinates y)*(actualChartJacobian W.coordinates y).det)
    (u v:ℝ) (y:E) (hy:y∈W.dom):
    let c:=Complex.mk u v
    let s:=fun z=>(W.read z).val
    let D:=actualOrientedDual o H.g H.F
    let B:=actualRecoveryUnrotateTensor H.F D u (-v)
    (fun i j=>c*W.originalMaxwell y i j)=
      actualRecoveryNativeOriginalComplexTensor s B (actualOrientedDual o H.g B) y:=by
  intro c s D B
  let Z:=fun z=>scaleForm c (W.originalMaxwell z)
  have read (A:MetricField M): W.pullOriginal A y=restMassActualNativeSpacetimeTensorPull s A y:=
    kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns W A y hy
  have dual (i j:Ix4):(W.originalMaxwell y i j).im=restMassActualNativeSpacetimeTensorPull s D y i j:=
    (W.actual_dual_in_chart o orient H.F y hy i j).trans (congrArg (fun N:FourMatrix=>N i j) (read D))
  have real (i j:Ix4):(W.originalMaxwell y i j).re=restMassActualNativeSpacetimeTensorPull s H.F y i j:=
    congrArg (fun N:FourMatrix=>N i j) (read H.F)
  have rat (i j:Ix4):(Z y i j).re=restMassActualNativeSpacetimeTensorPull s B y i j:=by
    change (c*W.originalMaxwell y i j).re=u*(restMassActualNativeSpacetimeTensorPull s H.F y i j)+(-v)*(restMassActualNativeSpacetimeTensorPull s D y i j)
    rw [Complex.mul_re,real,dual]
    change u*_ - v*_ =_
    ring
  have self:=actual_writtenSelfDual_complex_scale W.metric W.originalMaxwell (fun _=>c) y (W.originalMaxwell_selfDual y hy).2
  have hr(i j:Ix4):W.pullOriginal B y i j=1*readRealTwo Z y i j+0*readImagTwo Z y i j:=by
    rw [read B,one_mul,zero_mul,add_zero];exact (rat i j).symm
  have him(i j:Ix4):(Z y i j).im=restMassActualNativeSpacetimeTensorPull s (actualOrientedDual o H.g B) y i j:=by
    have h:=actual_Hodge_point_linearity W.metric (readRealTwo Z) (readImagTwo Z) y (W.pullOriginal B) 1 0 hr i j
    rw [one_mul,zero_mul,add_zero] at h
    calc
      _=hodgeTwo W.metric (readRealTwo Z) y i j:=congrArg (fun N:FourMatrix=>N i j) self.1.symm
      _=hodgeTwo W.metric (W.pullOriginal B) y i j:=h.symm
      _=W.pullOriginal (actualOrientedDual o H.g B) y i j:=W.actual_dual_in_chart o orient B y hy i j
      _=_:=congrArg (fun N:FourMatrix=>N i j) (read _)
  funext i j;apply Complex.ext
  · exact rat i j
  · exact him i j

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_complex_phase_has_as_its_two_real_native_fields_the_actual_rotated_Maxwell_tensor_and_the_true_metric_Hodge_of_that_very_tensor
