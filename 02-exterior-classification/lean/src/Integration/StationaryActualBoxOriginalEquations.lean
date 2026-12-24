import integration_tod3.StationaryActualAffinePhysicalReceipts
import integration_tod3.StationaryActualOrientedEquationsPull
import TOD4_ACTUAL_DUAL_JETS_R5
import TOD4_ACTUAL_LORENTZ_HODGE_SQUARE_R5
import integration_tod3.StationaryActualWrittenSelfDual

/-! The same physical original metric, field and dual in the actual
affine-time DOC chart, with all Einstein–Maxwell rows produced. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform
open scoped Manifold Topology ContDiff BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

def ActualAffinePhysicalBox.pullOriginal (W : ActualAffinePhysicalBox H p) (B : MetricField M) : Cov2 :=
  actualCoordinatePull W.coordinates (coordTensor B p.val)
def ActualAffinePhysicalBox.metric (W : ActualAffinePhysicalBox H p) : Cov2 := W.pullOriginal H.g

theorem original_written_metric_is_symmetric (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (x : SpaceTimeModel) : (coordTensor H.g p x).transpose=coordTensor H.g p x := by
  ext a b
  change coordTensor H.g p x b a=coordTensor H.g p x a b
  exact (chartB_axes (coordTensor H.g p) x b a).symm.trans
    ((chartB_symm H.g H.lorentz p x (eAxis b) (eAxis a)).trans
      (chartB_axes (coordTensor H.g p) x a b))

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem original_written_alternating (B : MetricField M) (hB : IsAlternating B)
    (p : M) (x : SpaceTimeModel) : (coordTensor B p x).transpose= -coordTensor B p x := by
  ext a b
  exact Tod4.coordTensor_skew B hB p x b a

theorem ActualAffinePhysicalBox.pull_smooth (W : ActualAffinePhysicalBox H p)
    (B : MetricField M) (hB : SmoothTwoTensor B) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>W.pullOriginal B x i j) W.dom := by
  let Ω := actualOriginalCoordinateDomain H p.val
  exact actual_coordinatePull_smoothOn (coordTensor B p.val) W.coordinates W.dom Ω
    W.dom_open W.coordinates_smooth W.chart_original_domain (fun a b=>
      (actualWrittenMetric_coefficient_contDiffOn B hB p.val a b).mono (fun _ h=>h.1)) i j

theorem ActualAffinePhysicalBox.metric_negative (W : ActualAffinePhysicalBox H p)
    (x : SpaceTimeModel) (hx : x∈W.dom) : (W.metric x).det<0 :=
  actual_coordinatePull_negative_det (coordTensor H.g p.val) W.coordinates x
    (actualWritten_lorentz_det_negative H.g H.lorentz p.val (W.chart_original_domain hx).1)
    (W.unit x hx)

theorem ActualAffinePhysicalBox.metric_frame (W : ActualAffinePhysicalBox H p)
    (x : SpaceTimeModel) (hx : x∈W.dom) :
    ∃ A : Mat,IsUnit A.det ∧ W.metric x=A.transpose*Tod4.ηLorentzFour*A := by
  let J := actualChartJacobian W.coordinates x
  obtain ⟨L,hL,hg⟩ := Tod4.actualWrittenLorentz_frame H.g H.lorentz p.val
    (W.chart_original_domain hx).1
  refine ⟨L*J,?_ , ?_⟩
  · rw [Matrix.det_mul]
    exact hL.mul (W.unit x hx)
  · change J.transpose*coordTensor H.g p.val (W.coordinates x)*J=(L*J).transpose*Tod4.ηLorentzFour*(L*J)
    rw [hg,Matrix.transpose_mul]
    noncomm_ring

theorem ActualAffinePhysicalBox.actual_dual_in_chart (W : ActualAffinePhysicalBox H p)
    (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (B : MetricField M) (x : SpaceTimeModel) (hx : x∈W.dom) (i j : Ix4) :
    hodgeTwo W.metric (W.pullOriginal B) x i j=
      W.pullOriginal (Tod4.actualOrientedDual o H.g B) x i j := by
  have dx := W.chart_original_domain hx
  exact actual_coordinate_hodge_pull_signed (coordTensor H.g p.val) (coordTensor B p.val)
    (coordTensor (Tod4.actualOrientedDual o H.g B) p.val) W.coordinates x (o.sign p.val (W.coordinates x))
    (o.sign_unit p.val _ dx.1 dx.2)
    (actualWritten_lorentz_det_negative H.g H.lorentz p.val dx.1) (orient x hx)
    (Tod4.actualOrientedDual_chart_receipt o H.g B H.lorentz p.val _ dx.1 dx.2) i j

set_option maxHeartbeats 900000 in
theorem ActualAffinePhysicalBox.einsteinMaxwell (W : ActualAffinePhysicalBox H p)
    (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (x : SpaceTimeModel) (hx : x∈W.dom) :
    EinsteinMaxwellAt W.metric (W.pullOriginal H.F) x := by
  let Ω := actualOriginalCoordinateDomain H p.val
  let D := Tod4.actualOrientedDual o H.g H.F
  apply actual_EM_with_physical_orientation (coordTensor H.g p.val)
    (coordTensor H.F p.val) (coordTensor D p.val) (o.sign p.val) W.coordinates W.dom Ω
    W.dom_open (actualOriginalCoordinateDomain_open H p.val) W.coordinates_smooth
    W.chart_original_domain W.unit
  · intro a b
    exact (actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p.val a b).mono (fun _ h=>h.1)
  · exact original_written_metric_is_symmetric H p.val
  · intro y hy
    exact actualWritten_lorentz_det_negative H.g H.lorentz p.val hy.1
  · intro y hy
    exact actualMetricJetAt H.F H.F_smooth p.val y hy.1
  · intro y hy
    exact Tod4.actualOrientedDual_metricJet H.actualOutside_isOpen o H.g H.F H.g_smooth H.F_smooth
      H.lorentz p.val y hy.1 hy.2
  · intro y _
    exact original_written_alternating H.F H.F_alt p.val y
  · intro y _
    exact original_written_alternating D (Tod4.actualOrientedDual_isAlternating o H.g H.F) p.val y
  · exact fun y hy=>o.sign_unit p.val y hy.1 hy.2
  · exact orient
  · exact fun y hy=>Tod4.actualOrientedDual_chart_receipt o H.g H.F H.lorentz p.val y hy.1 hy.2
  · exact fun y hy=>H.equations p.val y hy.1
  · exact fun y hy=>Tod4.actualDual_closed H.actualOutside_isOpen H.g H.F D H.equations
      (Tod4.actualOrientedDual_on o H.g H.F H.lorentz) p.val y hy.1 hy.2
  · exact hx

#print axioms ActualAffinePhysicalBox.metric_frame
#print axioms ActualAffinePhysicalBox.actual_dual_in_chart
#print axioms ActualAffinePhysicalBox.einsteinMaxwell
end
end EMClassification.Tod3.ChartCovariance

