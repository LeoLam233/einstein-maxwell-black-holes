import TOD2_FORWARD_KN_ACTUAL_THE_SPATIAL_CURVATURE_AND_PAIRED_ELECTRIC_FLUX_TWO_FORMS_ARE_RESTRICTIONS_OF_THE_SAME_ACTUAL_PROJECTIVE_MAXWELLS_WITHOUT_CHOOSING_LOCAL_VERTICAL_PRIMITIVES_M98
import TOD2_FORWARD_KN_ACTUAL_THE_FIRST_CHARGE_ROTATED_SPACETIME_TWO_FORM_IS_CONSTRUCTED_ON_THE_ORIGINAL_MANIFOLD_WITH_ITS_TRUE_SECOND_FIELD_AND_RAW_POTENTIAL_AND_NOT_PASSED_IN_AS_A_GAUSS_SLOT_M93
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualPhysicalCurvatureAndElectricPair (m b:ℝ) (q:ℂ) (A B:ChartBilinear×ChartBilinear):ChartBilinear×ChartBilinear:=
  let C:=(-m⁻¹) • (B.1+q.re • A.1+q.im • A.2)
  (C,B.2-(b/2) • C)

omit [IsManifold STModel ∞ M] in
theorem kn_actual_both_original_curvature_and_paired_electric_spacetime_tensors_pull_back_to_their_exact_written_rows_on_all_four_columns_of_any_genuine_map_into_the_original_spacetime
    (s:E→M) (A B:M→ChartBilinear×ChartBilinear) (m b:M→ℝ) (q:M→ℂ) (y:E):
    let W:=fun x=>knActualPhysicalCurvatureAndElectricPair (m x) (b x) (q x) (A x) (B x)
    let V:=actualRecoveryNativeOriginalComplexTensor s (fun x=>(A x).1) (fun x=>(A x).2) y
    let Z:=actualRecoveryNativeOriginalComplexTensor s (fun x=>(B x).1) (fun x=>(B x).2) y
    restMassActualNativeSpacetimeTensorPull s (fun x=>(W x).1) y=knActualElectromagneticCurvatureFourRead (m (s y)) (q (s y)) V Z ∧
    restMassActualNativeSpacetimeTensorPull s (fun x=>(W x).2) y=knActualOriginalElectricBookTwoRead (m (s y)) (b (s y)) (q (s y)) V Z:=by
  intro W V Z
  let L:=mfderiv NativeSpaceTimeModel STModel s y
  let x:=s y
  have curve(i j:Ix4):(W x).1 (L (eAxis i)) (L (eAxis j))=knActualElectromagneticCurvatureFourRead (m x) (q x) V Z i j:=by
    change (-(m x)⁻¹)*((B x).1 (L (eAxis i)) (L (eAxis j))+(q x).re*(A x).1 (L (eAxis i)) (L (eAxis j))+(q x).im*(A x).2 (L (eAxis i)) (L (eAxis j)))=
      -((B x).1 (L (eAxis i)) (L (eAxis j))+(q x).re*(A x).1 (L (eAxis i)) (L (eAxis j))+(q x).im*(A x).2 (L (eAxis i)) (L (eAxis j)))/m x
    ring
  constructor
  · ext i j;exact curve i j
  · ext i j
    change (B x).2 (L (eAxis i)) (L (eAxis j))-(b x/2)*(W x).1 (L (eAxis i)) (L (eAxis j))=(Z i j).im-(b x/2)*knActualElectromagneticCurvatureFourRead (m x) (q x) V Z i j
    rw [curve]
    rfl

def knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (θ:ℝ) (x:M):ChartBilinear×ChartBilinear:=
  let U:=(1-knActualRawPhysicalMarkedErnst H D x)/2
  let T:=D.a⁻¹ • H.T x
  let m:=(1+H.g x T T)/(2*Complex.normSq U)
  let φ:=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H D x
  let q:=writtenAngleQFirst U φ (Real.pi/2)
  let b:=(writtenAngleQSecond U (Real.pi/2)).im
  knActualPhysicalCurvatureAndElectricPair m b q (knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ x) (knActualGlobalOriginalHorizontalSecondFieldAt H D σ x)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_both_original_curvature_and_paired_electric_spacetime_tensors_pull_back_to_their_exact_written_rows_on_all_four_columns_of_any_genuine_map_into_the_original_spacetime
