import TOD2_FORWARD_KN_ACTUAL_ONE_PHYSICAL_HODGE_MARKED_ZERO_SPIN_COST_ON_THE_ORIGINAL_HORIZONTAL_SECTION_WITH_ITS_ADM_KILLING_CLOCK_AND_ACTUAL_COMPLEX_FIELDS_M88
import integration_tod3.StationaryActualBoxCorrectedRead
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualPhysicalCorrectedRealTwo (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (a b:M→ℝ):MetricField M:=
  fun x=>actualOriginalKillingTensor H x-(2:ℝ) • (a x • H.F x+b x • actualOrientedDual o H.g H.F x)

theorem kn_actual_every_true_Hodge_oriented_stationary_box_reads_one_actual_corrected_Killing_two_form_and_its_real_twist_on_the_very_same_original_four_tangent_columns
    {H:ClassificationInput (M:=M) (S:=S)} {p:H.outside} (P:ActualAffinePhysicalBox H p)
    (o:ActualOrientationOn H.outside) (mark:∀z∈P.dom,0<o.sign p.val (P.coordinates z)*(actualChartJacobian P.coordinates z).det)
    (a b:M→ℝ) (y:E) (hy:y∈P.dom):
    let s:=fun z=>(P.read z).val
    P.originalCorrected a b y=actualRecoveryNativeOriginalComplexTensor s (knActualPhysicalCorrectedRealTwo H o a b) (actualCorrectedTwistTwo H o a b) y:=by
  intro s
  let Y:=actualOriginalKillingTensor H
  let F:=H.F
  let D:=actualOrientedDual o H.g F
  let read (A:MetricField M):P.pullOriginal A y=restMassActualNativeSpacetimeTensorPull s A y:=kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns P A y hy
  let L:=mfderiv NativeSpaceTimeModel STModel s y
  funext i j
  apply Complex.ext
  · have real:=(P.originalCorrected_slots a b y i j).1
    rw [P.killing_reads_physical y hy i j,P.actual_dual_in_chart o mark F y hy i j,read Y,read F,read D] at real
    change (P.originalCorrected a b y i j).re=(knActualPhysicalCorrectedRealTwo H o a b (s y)) (L (eAxis i)) (L (eAxis j))
    rw [real]
    change Y (s y) (L (eAxis i)) (L (eAxis j))-2*(a (s y)*F (s y) (L (eAxis i)) (L (eAxis j))+b (s y)*D (s y) (L (eAxis i)) (L (eAxis j)))=_
    rfl
  · exact (P.originalCorrected_im_physical o mark a b y hy i j).trans (congrArg (fun N:FourMatrix=>N i j) (read (actualCorrectedTwistTwo H o a b)))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_true_Hodge_oriented_stationary_box_reads_one_actual_corrected_Killing_two_form_and_its_real_twist_on_the_very_same_original_four_tangent_columns
