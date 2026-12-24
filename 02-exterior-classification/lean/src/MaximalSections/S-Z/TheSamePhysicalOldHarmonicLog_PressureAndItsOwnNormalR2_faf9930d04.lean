import C30RTod5TheOldHarmonicLogComparisonCenterKeepsTheSameUnscaledTrueCartesianHeightDifferentialExactlyR2
import C30RTod5TheActualHarmonicLogGramCongruenceAndItsFixedCompactDiagonalFactorsKeepEveryTrueDerivativeR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

/-- The true rescaled-old graph pressure at the log-wall center
is exactly its genuine Cartesian pressure, including the four
mixed slots. No assumption of weak small slope or of an
independently flat exterior enters this equality. -/
theorem c30rTod5_the_actual_old_harmonic_center_preserves_its_complete_physical_metric_conormal_and_native_pressure_in_the_original_Cartesian_graph
    (B:V→Mat)(v:V→ℝ)(q:V)(ε:ℝ)(ep:0<ε)(vs:DifferentiableAt ℝ v q):
    let x:=endUnitAxis (0:Ix3)
    let s:=fun y:V=>actualAxisRepack.symm (0,y)
    let b:=fun y:V=>q+ε • c30rTod5HarmonicLogSpatialReceiver (s y)
    let h:=fun y:V=>ε⁻¹*v (b y)
    let raw:Cov2:=fun w:E=>B (actualAxisRepack w).2
    let G:=c30rTod5HarmonicLogWrittenMetric (fun y=>B (q+ε • y))
    let z:=actualGraphTiltedRepackImmersion h x
    let z₀:=actualGraphTiltedRepackImmersion v q
    G z=raw z₀ ∧
    stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z=
      stationaryGraphPressure raw (actualGraphVerticalPhysicalSlope v) z₀ ∧
    stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z=
      stationaryGraphNormalCoord raw (actualGraphVerticalPhysicalSlope v) z₀:=by
  intro x s b h raw G z z₀
  have r:axisRead 1 z=1:=by change endUnitAxis (0:Ix3) 0=1;simp [endUnitAxis]
  have a:axisRead 2 z=0:=by change endUnitAxis (0:Ix3) 1=0;simp [endUnitAxis]
  have b₀:axisRead 3 z=0:=by change endUnitAxis (0:Ix3) 2=0;simp [endUnitAxis]
  have ζ:c30rTod5HarmonicLogSpatialReceiver z=0:=by
    simp [c30rTod5HarmonicLogSpatialReceiver,r,a,b₀]
  have p:raw z₀=B q:=by
    change B (actualAxisRepack (actualAxisRepack.symm (v q,q))).2=_
    rw [actualAxisRepack.apply_symm_apply]
  have g:G z=raw z₀:=by
    rw [p]
    ext i j
    simp [G,c30rTod5HarmonicLogWrittenMetric,c30rTod5HarmonicLogWrittenEntryFactor,c30rTod5HarmonicLogAxisFactor,ζ,r]
  have d:actualGraphVerticalPhysicalSlope h z=actualGraphVerticalPhysicalSlope v z₀:=
    (c30rTod5_the_same_old_harmonic_height_recovers_its_exact_unscaled_cartesian_slope_at_the_true_logarithmic_wall_center v q ε ep vs).2.2
  refine ⟨g,?_,?_⟩
  · unfold stationaryGraphPressure
    rw [g,d]
  · unfold stationaryGraphNormalCoord stationaryGraphPressure
    rw [g,d] <;> rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_harmonic_center_preserves_its_complete_physical_metric_conormal_and_native_pressure_in_the_original_Cartesian_graph

