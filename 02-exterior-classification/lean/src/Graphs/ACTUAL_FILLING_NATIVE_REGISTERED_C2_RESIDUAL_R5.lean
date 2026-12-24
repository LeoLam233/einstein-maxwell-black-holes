import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_CURRENT_FIXED_MEAN_R7
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_REGISTERED_C1_CURRENT_R7

/-! The actual nonlinear residual of a C² stationary graph
is a scalar on the fixed compact physical volume. The local
density-normalized divergence is exactly its written expression,
and the global zero-mean constraint is automatic. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

set_option autoImplicit false in
structure ActualFillingC2RegisteredGraphData (A : ActualSpatialMetricAtlas B) where
  G : B→Cov2
  read : B→SpaceModel→SpaceTimeModel
  slope : B→GraphSlopeField
  metricSmooth : ∀ q i j,ContDiffOn ℝ ∞ (fun y=>G q (read q y) i j) (A.chart q).target
  slopeC1 : ∀ q i,ContDiffOn ℝ 1 (fun y=>slope q (read q y) i) (A.chart q).target
  negative : ∀ q y,y∈(A.chart q).target→(G q (read q y)).det<0
  inverseSymmetric : ∀ q y,y∈(A.chart q).target→
    ((G q (read q y))⁻¹).transpose=(G q (read q y))⁻¹
  pressure : ∀ q y,y∈(A.chart q).target→0<stationaryGraphPressure (G q) (slope q) (read q y)
  transitionC2 : ∀ s t x,x∈(A.chart s).source∩(A.chart t).source→
    ContDiffAt ℝ 2 (A.transition s t) (A.chart s x)
  metricChange : ∀ s t x,x∈(A.chart s).source∩(A.chart t).source→
    let y := A.chart s x
    let z := A.chart t x
    let J := actualSpatialJacobian (A.transition s t) y
    let C := actualFillingStationaryBlock J
    G s (read s y)=C.transpose*(G t (read t z))*C
  slopeChange : ∀ s t x,x∈(A.chart s).source∩(A.chart t).source→
    let J := actualSpatialJacobian (A.transition s t) (A.chart s x)
    slope s (read s (A.chart s x))=J.transpose.mulVec (slope t (read t (A.chart t x)))

def ActualFillingC2RegisteredGraphData.current {A : ActualSpatialMetricAtlas B}
    (u : ActualFillingC2RegisteredGraphData A) : ActualFillingC1PhysicalCurrent A where
  field := actualFillingRegisteredGraphCurrent A u.G u.read u.slope
  diff := actualFilling_registered_nonlinear_current_is_true_C1 A u.G u.read u.slope
    u.metricSmooth u.slopeC1 u.negative u.pressure
  chartTwo := u.transitionC2
  chartRead := actualFilling_registered_graph_current_same_written_overlap A u.G u.read u.slope
    u.inverseSymmetric (fun q y hy=>isUnit_iff_ne_zero.mpr (u.negative q y hy).ne)
    u.pressure u.metricChange u.slopeChange

def ActualFillingC2RegisteredGraphData.residual {A : ActualSpatialMetricAtlas B}
    (u : ActualFillingC2RegisteredGraphData A) : B→ℝ := u.current.samePhysicalDiv

theorem ActualFillingC2RegisteredGraphData.residual_reads_actual_written
    {A : ActualSpatialMetricAtlas B} (u : ActualFillingC2RegisteredGraphData A)
    (p x : B) (hx : x∈(A.chart p).source) :
    u.residual x =
      actualSpatialCoordinateDivergence
        (actualNativeSpatialVolumeCurrent (A.metric p)
          (actualFillingRegisteredGraphCurrent A u.G u.read u.slope p)) (A.chart p x)/
        actualHorizontalChartDensity (A.metric p) (A.chart p x) :=
  u.current.same_written_div_on_overlap x p x ⟨A.memSource x,hx⟩

variable [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
  [SecondCountableTopology B] [T2Space B] [IsManifold CutModel ∞ B] [CompactSpace B]

theorem ActualFillingC2RegisteredGraphData.residual_same_fixed_volume_mean_zero
    {A : ActualSpatialMetricAtlas B} [IsFiniteMeasure A.volume]
    (u : ActualFillingC2RegisteredGraphData A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target) :
    Integrable u.residual A.volume ∧ (∫ x,u.residual x ∂A.volume)=0 :=
  actualFilling_physical_C1_current_same_fixed_mean_zero A u.current he

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.current
#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.residual_reads_actual_written
#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.residual_same_fixed_volume_mean_zero