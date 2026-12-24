import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_COMPACT_STATIONARY_ADM_ZERO_WRITES_ITS_TRUE_FULL_JET_FLUX_WITH_ZERO_TIME_SOURCE_R6
import TOD4_TOD5_GRAPH_ACTUAL_ONE_SMOOTH_COMPACT_ADM_ZERO_GIVES_ITS_OWN_NEARBY_TRUE_HOLDER_ZEROS_WITHOUT_AN_EXTRA_INVERSE_R5

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix MeasureTheory
open Tod3.SpinClifford Tod3.SpinWeak Tod3.ChartCovariance Tod3.StationaryTransform Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

set_option maxHeartbeats 0 in
/-- The current used by the R11 classical first-jet equation is the
same current as the density-normalized ADM residual of the physical
filled graph. The equality does not presume that the residual is zero. -/
theorem c30rLead14_stationary_full_jet_divergence_reads_the_same_compact_ADM_residual
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (u : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible s u) (p x : B) (X : x∈(A.chart p).source) :
    let y := A.chart p x
    let a := u∘(A.chart p).symm
    let J := actualGraphFullJetDisplay a
    let G := D.metricAt s p
    actualFillingCompactADMPhysicalResidual A D s u x=
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (actualGraphVerticalFrozenJetFlux G i.succ∘J) y)/
        actualHorizontalChartDensity (A.metric p) y := by
  intro y a J G
  let R := D.registerSameHeight s u UC P
  let READ := actualFillingNativeADMRead p
  let B₀ := actualNativeSpatialVolumeCurrent (A.metric p)
    (actualFillingRegisteredGraphCurrent A R.G R.read R.slope p)
  let A₀ := fun i : Ix3=>actualGraphVerticalFrozenJetFlux G i.succ∘J
  have slope (z : SpaceTimeModel) :
      actualGraphVerticalPhysicalSlope a z=actualFillingNativeGraphSlope A u p z := by
    funext i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis a (actualAxisRepack z).2 i
  have flux (i : Ix3) (z : SpaceModel) (Y : z∈(A.chart p).target) : B₀ z i=A₀ i z := by
    let F := actualFillingNativeGraphSlope A u p
    let ρ := actualHorizontalChartDensity (A.metric p) z
    have ρ₀ : ρ≠0 := (Real.sqrt_pos.mpr (A.metricPositive p z Y)).ne'
    have readF : A₀ i z=stationaryGraphSpatialFlux G F (READ z) i := by
      let k := (J z).2.2
      change actualGraphVerticalFrozenJetFlux G i.succ (z,a z,k)=_
      rw [actualFilling_native_ADM_frozen_flux_is_exactly_independent_of_its_true_height A D s p i.succ z k (a z) 0,
        ←actualGraph_frozen_jet_flux_same_true_regraph_slope G a i.succ z 0]
      change chartVolumeDensity G (READ z)*
        stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope a) (READ z) i.succ=_
      have eq : actualGraphVerticalPhysicalSlope a=F := funext slope
      simp only [eq,stationaryGraphSpatialFlux]
    change ρ*(stationaryGraphSpatialFlux G F (READ z) i/ρ)=A₀ i z
    rw [readF,mul_comm ρ,div_mul_cancel₀ _ ρ₀]
  have c0 : R.residual=actualFillingCompactADMPhysicalResidual A D s u := by
    funext x
    rw [R.residual_reads_actual_written x x (A.memSource x)] <;> rfl
  rw [←c0,R.residual_reads_actual_written p x X]
  change actualSpatialCoordinateDivergence B₀ y/actualHorizontalChartDensity (A.metric p) y=
    (∑ i : Ix3,chartDirectional (endUnitAxis i) (A₀ i) y)/actualHorizontalChartDensity (A.metric p) y
  congr 1
  unfold actualSpatialCoordinateDivergence
  apply Finset.sum_congr rfl
  intro i _
  have same : A₀ i=ᶠ[𝓝 y] (fun z=>B₀ z i) :=
    ((A.chart p).open_target.eventually_mem ((A.chart p).map_source X)).mono
      (fun z Z=>(flux i z Z).symm)
  change (fderiv ℝ (fun z=>B₀ z i) y) (endUnitAxis i)=(fderiv ℝ (A₀ i) y) (endUnitAxis i)
  rw [same.fderiv_eq]

theorem c30rLead14_the_actual_local_stationary_jet_equations_pay_the_global_unprojected_residual
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (u : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible s u)
    (laws : ∀ p y,y∈(A.chart p).target→
      let a := u∘(A.chart p).symm
      let J := actualGraphFullJetDisplay a
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (actualGraphVerticalFrozenJetFlux (D.metricAt s p) i.succ∘J) y)=0) :
    actualFillingCompactADMPhysicalResidual A D s u=0 := by
  funext x
  rw [c30rLead14_stationary_full_jet_divergence_reads_the_same_compact_ADM_residual A D s u UC P x x (A.memSource x)]
  change _ = (0 : ℝ)
  simpa only [zero_div] using congrArg (fun c : ℝ=>c/actualHorizontalChartDensity (A.metric x) (A.chart x x))
    (laws x (A.chart x x) ((A.chart x).map_source (A.memSource x)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_the_actual_local_stationary_jet_equations_pay_the_global_unprojected_residual
