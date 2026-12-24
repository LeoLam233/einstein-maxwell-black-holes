import C30RSeatEndsTheOriginalExtremeBlackHoleEndHasItsLiteralRankOneDeformedMetricModelAndUniformErrorsInEveryNativeCorotatingJetOnAllTimesAndTheWholePhysicalErnstParameterIntervalR5
import C30RSeatEndsTheActualCorotatingIsometryCarriesTheGenuineStationaryAngularGeneratorAndLeavesEveryErnstCoefficientOfItsTransformedPhysicalScreenUnchangedR4
import C30RSeatEndsTheRankOneExtremeModelOfTheActualSharpErnstFamilyHasItsOwnTrueAreaAndExactHorizontalUnitNormalFluxInOneOriginalAngularRoom
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)


/-- All sixteen slots in the registered limiting metric are those of the
physical angular screen and common normal weight, in precisely the same
oriented material-angle generator, including at stationary poles. -/
theorem the_explicit_canonical_extreme_limit_on_this_original_corotating_writer_is_the_same_metric_whose_actual_area_and_horizontal_normal_density_are_computed
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (Γ:C→ℝ)(horizon:C→(ℝ×(ℝ×ℝ)))(P:ℝ→C→C)(up:Bool)(i:C)(s:ℝ)(z:E):
 let e:=chartAt Ω i
 let y:=chargedGaussianAngleProjection z
 let R:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
 let Y:=fderiv ℝ (fun w:ℝ×Ω=>e (P (orientedStationaryTime up w.1) (e.symm w.2))) (0,y) (1,0)
 let pot:=horizon (e.symm y)
 let L:=actualExtremeSharpCanonicalAngularWeight s (R Y Y) pot.1 pot.2.1 pot.2.2
 let S:=L • c30rTod5NativeSharpEndScreen R Y ((1-s)/(1+s))
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm) y
 ∀a b:Ix4,originalSharpExtremePhysicalLimit A Γ horizon P up i s z a b=
 actualNHDegenerateStaticTimeModel S (L*Γ (e.symm y)) (axisRead 1 z) w
  (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b)):=by
  intro e y R Y pot L S w a b
  change originalExtremeSharpHorizonSlot R (Γ (e.symm y)) (axisRead 1 z) w Y s pot.1 pot.2.1 pot.2.2 a b=_
  simp only [S,L,actualExtremeSharpCanonicalAngularWeight,originalExtremeSharpHorizonSlot,c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,mul_neg,sub_neg_eq_add]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_explicit_canonical_extreme_limit_on_this_original_corotating_writer_is_the_same_metric_whose_actual_area_and_horizontal_normal_density_are_computed
