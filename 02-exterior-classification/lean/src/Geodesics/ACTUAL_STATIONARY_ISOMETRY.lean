import GEODESIC_ACTUAL_WRITTEN_ISOMETRY
import STATIONARY_WRITTEN_CHART_CORE_R3

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

open scoped ContDiff
noncomputable section

variable (H : ClassificationInput (M:=M) (S:=S))

def stationWrite (t : ℝ) (p q : M) : SpaceTimeModel → SpaceTimeModel :=
  extChartAt STModel q ∘ (H.flow.eval t ∘ (extChartAt STModel p).symm)

theorem stationWrite_derivative (t : ℝ) (p q : M) {z : SpaceTimeModel}
    (hz : z ∈ (extChartAt STModel p).target)
    (hq : H.flow.eval t ((extChartAt STModel p).symm z) ∈ (extChartAt STModel q).source)
    (w : SpaceTimeModel) :
    let x := (extChartAt STModel p).symm z
    fderiv ℝ (H.stationWrite t p q) z w =
      chartForward q (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x
        (mfderiv STModel STModel (extChartAt STModel p).symm z w)) := by
  dsimp only
  rw [← mfderiv_eq_fderiv]
  exact writtenChart_actual_chain _ p q z w hz
    ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))
    (by simpa only [extChartAt_source] using hq)

theorem stationWrite_metric (t : ℝ) (p q : M) {z : SpaceTimeModel}
    (hz : z ∈ (extChartAt STModel p).target)
    (hq : H.flow.eval t ((extChartAt STModel p).symm z) ∈ (extChartAt STModel q).source)
    (v w : SpaceTimeModel) :
    immersionMetric (coordTensor H.g q) (H.stationWrite t p q) z v w =
      chartB (coordTensor H.g p) z v w := by
  let x := (extChartAt STModel p).symm z
  let A := mfderiv STModel STModel (extChartAt STModel p).symm z
  let B := mfderiv STModel STModel (H.flow.eval t) x
  let y := H.flow.eval t x
  have hd (u : SpaceTimeModel) :
      chartBackward q y (fderiv ℝ (H.stationWrite t p q) z u) = B (A u) := by
    rw [H.stationWrite_derivative t p q hz hq u]
    exact chartBackward_forward q y hq _
  change chartB (coordTensor H.g q) (extChartAt STModel q y)
    (fderiv ℝ (H.stationWrite t p q) z v) (fderiv ℝ (H.stationWrite t p q) z w) = _
  rw [chartB_read_at_source H.g q y hq,hd,hd]
  exact ((H.metric_stationary t).2 x (A v) (A w)).symm.trans (chartB_physical H.g p z v w).symm

theorem stationWrite_isometry (t : ℝ) (p q : M) {z : SpaceTimeModel}
    (hz : z ∈ (extChartAt STModel p).target)
    (hq : H.flow.eval t ((extChartAt STModel p).symm z) ∈ (extChartAt STModel q).source) :
    WrittenIsometryAt (coordTensor H.g p) (coordTensor H.g q) (H.stationWrite t p q) z := by
  have h1 : ContMDiffAt STModel STModel ∞ (extChartAt STModel p).symm z :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)
  have h2 : ContMDiffAt STModel STModel ∞ (H.flow.eval t ∘ (extChartAt STModel p).symm) z :=
    (H.metric_stationary t).1.contMDiffAt.comp z h1
  have h3 : ContMDiffAt STModel STModel ∞ (extChartAt STModel q)
      (H.flow.eval t ((extChartAt STModel p).symm z)) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hq)
  refine ⟨(h3.comp z h2).contDiffAt.of_le (by simp),?_⟩
  filter_upwards [(isOpen_extChartAt_target p).eventually_mem hz,
    h2.continuousAt.eventually ((isOpen_extChartAt_source q).eventually_mem hq)] with u hu hU
  exact H.stationWrite_metric t p q hu hU

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.stationWrite_derivative
#print axioms EMClassification.ClassificationInput.stationWrite_metric
#print axioms EMClassification.ClassificationInput.stationWrite_isometry
