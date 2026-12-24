import C30RLead14ActualStaticSeedR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_FILLED_STATIONARY_METRIC_ITSELF_PRODUCES_ITS_TRUE_STATIC_BASE_SHIFT_AND_EXACT_ADM_HOMOTOPY_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

set_option maxHeartbeats 0 in
/-- The stationary metric of the actual filled double, read in the
one temporal clock, itself yields its full shift homotopy and the
true registered initial maximal height. The endpoint at one is
literally the same original metric in every physical chart. -/
theorem c30rLead14_the_same_physical_temporal_filling_generates_its_true_homotopy_and_maximal_seed
    (A : ActualSpatialMetricAtlas B) (g : B→SpaceModel→Matrix Ix4 Ix4 ℝ)
    (gS : ∀ p i j,ContDiffOn ℝ ∞ (fun x=>g p x i j) (A.chart p).target)
    (gN : ∀ p y,y∈(A.chart p).target→(g p y).det<0)
    (gSym : ∀ p y,y∈(A.chart p).target→(g p y).transpose=g p y)
    (time : ∀ p y,y∈(A.chart p).target→(g p y)⁻¹ 0 0<0)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (cov : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      let C := actualFillingStationaryBlock (actualSpatialJacobian (A.transition p q) (A.chart p x))
      g p (A.chart p x)=C.transpose*g q (A.chart q x)*C) :
    ∃ (D : ActualFillingNativeADMAtlas A) (S₀ : ActualFillingC2RegisteredGraphData A),
      (∀ p y,D.shift p y=actualFillingReadOriginalADMShift (g p y)) ∧
      (∀ p y,D.metricAt 1 p (actualFillingNativeADMRead p y)=g p y) ∧
      (∀ s p y,y∈(A.chart p).target→((D.metricAt s p (actualFillingNativeADMRead p y))⁻¹) 0 0=
        (g p y)⁻¹ 0 0) ∧
      (∀ p y,y∈(A.chart p).target→∀ i : Ix3,((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0) ∧
      D.pressureAdmissible 0 (fun _=>0) ∧
      S₀.G=D.metricAt 0 ∧ S₀.read=actualFillingNativeADMRead ∧
      S₀.slope=actualFillingNativeGraphSlope A (fun _=>0) ∧ S₀.residual=(fun _=>0) := by
  obtain ⟨D,sh,one,t,z⟩ :=
    actualFilling_the_same_real_filled_temporal_stationary_metric_produces_the_true_zero_and_one_ADM_metric_endpoints
      A g gS gN gSym time tr cov
  have t0 (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0 :=
    (t 0 p y Y).symm ▸ time p y Y
  obtain ⟨Press,S₀,SG,Sr,Sp,Sres⟩ :=
    c30rLead14_the_original_zero_shift_static_metric_starts_its_real_registered_graph_equation A D t0 z
  exact ⟨D,S₀,sh,one,t,z,Press,SG,Sr,Sp,Sres⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_the_same_physical_temporal_filling_generates_its_true_homotopy_and_maximal_seed
