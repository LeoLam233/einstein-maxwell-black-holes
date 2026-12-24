import TOD2_FORWARD_KN_ACTUAL_A_POSITIVELY_ORIENTED_ORIGINAL_SECTION_CHART_KEEPS_ITS_EXACT_COORDINATES_IN_THE_RAW_ADM_EINSTEIN_MAXWELL_SOURCE_AND_THE_FULL_HORIZONTALLY_TRANSFORMED_METRIC_M86
import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_FULLY_MEASURED_PAIRED_FRAME_TIES_BOTH_ERNST_SCALARS_THE_GENUINE_SHIFT_AND_THE_ENTIRE_NATIVE_SECOND_FUNDAMENTAL_FORM_TO_ITS_ZERO_COST_M42
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualZeroSpinOnTheGenuineHorizontalSlice (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F Hc:E→Two) (sg:ℝ):Prop:=
  let U:=originalU Er
  let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U (Real.pi/2))
  let G:=registeredAngleMetric g U w (Real.pi/2)
  let A:=registeredAngleFirst U Φ F Hc w (Real.pi/2)
  let B:=registeredAngleSecond U Hc w (Real.pi/2)
  let K:=actualRecoveryPrescribedNativeSpatialCurvature (w 0) U Hc
  ∀x,restTimeWrittenSlice 0 x∈Ω→knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) K sg
    (fun z=>Φ z/U z) (knActualOriginalReducedSecondPotential Er) (restTimeWrittenSlice 0 x)

def knActualMarkedBoxReadsItsOwnPhysicalSpinCost (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ) (θ:ℝ)
    {p:(knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)).outside}
    (P:ActualAffinePhysicalBox (knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)) p):Prop:=
  let s:=fun z:E=>(P.read z).val
  let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  knActualZeroSpinOnTheGenuineHorizontalSlice P.dom P.metric (knActualRawPhysicalMarkedErnst H D ∘ s)
    (fun z=>Complex.mk (Real.cos θ) (Real.sin θ)*P.originalPhi (fun x=>D.a⁻¹*D.electric x) (fun x=>D.a⁻¹*D.magnetic x) z)
    (actualRecoveryNativeOriginalComplexTensor s E₀ (actualOrientedDual D.orientation H.g E₀))
    (P.originalCorrected (fun x=>D.a⁻¹*D.electric x) (fun x=>D.a⁻¹*D.magnetic x)) 1

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.knActualMarkedBoxReadsItsOwnPhysicalSpinCost
