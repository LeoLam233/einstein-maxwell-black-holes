import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_HEIGHT_PRESSURE_OPEN_R3
import TOD4_MAXIMAL_FILLING_SHIFT_R2

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SwitchedFlux Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

theorem c30rLead14_actual_constant_filling_height_has_truly_zero_written_slope
    (A : ActualSpatialMetricAtlas B) (q : B) (c : ℝ) :
    actualFillingNativeGraphSlope A (fun _=>c) q=(fun _ _=>0) := by
  funext y i
  unfold actualFillingNativeGraphSlope chartDirectional
  change fderiv ℝ (fun _ : SpaceModel=>c) (actualAxisRepack y).2 (endUnitAxis i)=0
  simp

set_option maxHeartbeats 0 in
/-- At the real zero-shift end, the constant zero graph is the
globally registered maximal solution, not only a pointwise model.
Its exact fixed-volume residual vanishes in every overlapping
actual chart. -/
theorem c30rLead14_the_original_zero_shift_static_metric_starts_its_real_registered_graph_equation
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (cross : ∀ p y,y∈(A.chart p).target→∀ i : Ix3,
      ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0) :
    D.pressureAdmissible 0 (fun _=>0) ∧
    ∃ S : ActualFillingC2RegisteredGraphData A,
      S.G=D.metricAt 0 ∧ S.read=actualFillingNativeADMRead ∧
      S.slope=actualFillingNativeGraphSlope A (fun _=>0) ∧ S.residual=(fun _=>0) := by
  have uC (p : B) : ContDiffOn ℝ 2 ((fun _ : B=>(0:ℝ))∘(A.chart p).symm) (A.chart p).target := contDiffOn_const
  have p0 : D.pressureAdmissible 0 (fun _=>0) := by
    intro p y Y
    rw [c30rLead14_actual_constant_filling_height_has_truly_zero_written_slope]
    simpa [stationaryGraphPressure] using neg_pos.mpr (time p y Y)
  let S := D.registerSameHeight 0 (fun _=>0) uC p0
  refine ⟨p0,⟨S,rfl,rfl,rfl,?_⟩⟩
  funext x
  rw [S.residual_reads_actual_written x x (A.memSource x)]
  let U := (A.chart x).target
  let V := actualNativeSpatialVolumeCurrent (A.metric x) (actualFillingRegisteredGraphCurrent A S.G S.read S.slope x)
  have v0 (y : SpaceModel) (Y : y∈U) : V y=0 := by
    funext i
    have flux : stationaryGraphSpatialFlux (D.metricAt 0 x) (fun _ _=>0) (actualFillingNativeADMRead x y) i=0 := by
      unfold stationaryGraphSpatialFlux stationaryGraphNormalCoord
      simp [cross x y Y i]
    simp only [V,actualNativeSpatialVolumeCurrent,actualFillingRegisteredGraphCurrent]
    change actualHorizontalChartDensity (A.metric x) y *
      (stationaryGraphSpatialFlux (D.metricAt 0 x) (actualFillingNativeGraphSlope A (fun _=>0) x)
        (actualFillingNativeADMRead x y) i/Real.sqrt (A.metric x y).det)=0
    rw [c30rLead14_actual_constant_filling_height_has_truly_zero_written_slope,flux,zero_div,mul_zero]
  have e0 : actualSpatialCoordinateDivergence V (A.chart x x)=0 := by
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_eq_zero
    intro i _
    have q : (fun y=>V y i)=ᶠ[𝓝 (A.chart x x)] (fun _=>0) :=
      ((A.chart x).open_target.eventually_mem ((A.chart x).map_source (A.memSource x))).mono (fun y Y=>congrFun (v0 y Y) i)
    unfold normCutSpatialPartial
    rw [q.fderiv_eq]
    simp
  change actualSpatialCoordinateDivergence V (A.chart x x)/
    actualHorizontalChartDensity (A.metric x) (A.chart x x)=0
  rw [e0,zero_div]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_the_original_zero_shift_static_metric_starts_its_real_registered_graph_equation
