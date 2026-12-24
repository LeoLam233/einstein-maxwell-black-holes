import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_REGISTERED_C2_RESIDUAL_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_HEIGHT_RAY_COEFFICIENTS_R2

/-! Along one actual height ray, the fixed-volume residual is
the divergence of the original graph flux with that same slope.
Only a germ of the chart is used; the reference density cancels
before taking the physical spatial derivative. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

theorem actualFilling_same_registered_height_ray_has_original_divergence
    (A : ActualSpatialMetricAtlas B) (U : ActualFillingC2RegisteredGraphData A)
    (G : Cov2) (p v : GraphSlopeField) (r : SpaceModel→SpaceTimeModel)
    (q : B) (y : SpaceModel) (Y : y∈(A.chart q).target) (t : ℝ)
    (parameter : U.G q=G) (read : U.read q=r)
    (slope : ∀ᶠ x in 𝓝 y,U.slope q (r x)=actualFillingSameWrittenSlopeRay p v t (r x)) :
    U.residual ((A.chart q).symm y)=
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (fun x=>
        stationaryGraphSpatialFlux G (actualFillingSameWrittenSlopeRay p v t) (r x) i) y)/
      actualHorizontalChartDensity (A.metric q) y := by
  let e := A.chart q
  let ρ := actualHorizontalChartDensity (A.metric q)
  let J := actualFillingRegisteredGraphCurrent A U.G U.read U.slope q
  let a := actualFillingSameWrittenSlopeRay p v t
  have E (i : Ix3) : (fun x=>ρ x*J x i)=ᶠ[𝓝 y] (fun x=>stationaryGraphSpatialFlux G a (r x) i) := by
    filter_upwards [e.open_target.eventually_mem Y,slope] with x X V
    have P : ρ x≠0 := (Real.sqrt_pos.mpr (A.metricPositive q x X)).ne'
    change ρ x*(stationaryGraphSpatialFlux (U.G q) (U.slope q) (U.read q x) i/ρ x)=_
    rw [parameter,read]
    rw [show stationaryGraphSpatialFlux G (U.slope q) (r x) i=stationaryGraphSpatialFlux G a (r x) i by
      unfold stationaryGraphSpatialFlux stationaryGraphNormalCoord stationaryGraphPressure
      rw [V]]
    rw [mul_comm,div_mul_cancel₀ _ P]
  rw [U.residual_reads_actual_written q (e.symm y) (e.map_target Y),e.right_inv Y]
  congr 1
  unfold actualSpatialCoordinateDivergence
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ (fun x=>ρ x*J x i) y) (endUnitAxis i)=_
  rw [(E i).fderiv_eq]
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_registered_height_ray_has_original_divergence
