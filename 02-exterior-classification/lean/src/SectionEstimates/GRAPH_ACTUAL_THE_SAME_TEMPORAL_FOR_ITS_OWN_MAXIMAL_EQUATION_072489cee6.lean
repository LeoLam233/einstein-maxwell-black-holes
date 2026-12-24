import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_GRAPH_INDUCED_ATLAS
import integration_tod3.SpinActualSpatialVolumeAtlas
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_INDUCED_POSITIVITY_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace MeasureTheory
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

/-- The actual stationary metric's own coordinate book, before a
reference spatial metric, density, solution, or inverse is chosen.
All chart changes keep the same stationary coordinate. -/
structure ActualFillingTimeInvariantMetricCoordinateBook (B : Type*) [TopologicalSpace B] where
  chart : B→OpenPartialHomeomorph B SpaceModel
  at_source : ∀ p,p∈(chart p).source
  chart_change : ∀ p q x,x∈(chart p).source∩(chart q).source→
    ContDiffAt ℝ ∞ (fun y=>chart q ((chart p).symm y)) (chart p x)
  metric : B→SpaceModel→Matrix Ix4 Ix4 ℝ
  smooth : ∀ p i j,ContDiffOn ℝ ∞ (fun y=>metric p y i j) (chart p).target
  negative : ∀ p y,y∈(chart p).target→(metric p y).det<0
  symmetric : ∀ p y,y∈(chart p).target→(metric p y).transpose=metric p y
  temporal : ∀ p y,y∈(chart p).target→((metric p y)⁻¹) 0 0<0
  covariance : ∀ p q x,x∈(chart p).source∩(chart q).source→
    let J := actualSpatialJacobian (fun y=>chart q ((chart p).symm y)) (chart p x)
    let K := actualFillingStationaryBlock J
    metric p (chart p x)=K.transpose*metric q (chart q x)*K

def ActualFillingTimeInvariantMetricCoordinateBook.ownTimeZeroGram
    (D : ActualFillingTimeInvariantMetricCoordinateBook B) (p : B) : SpatialCov2 :=
  fun y=>actualFillingAdaptedSpatialMetric (D.metric p y)

theorem ActualFillingTimeInvariantMetricCoordinateBook.ownTimeZeroGramReadsItsExactPositiveDet
    (D : ActualFillingTimeInvariantMetricCoordinateBook B) (p : B) (y : SpaceModel) (Y : y∈(D.chart p).target) :
    (D.ownTimeZeroGram p y).det=((D.metric p y)⁻¹) 0 0*(D.metric p y).det ∧
    0<(D.ownTimeZeroGram p y).det := by
  have n := D.negative p y Y
  have t := D.temporal p y Y
  have det : (D.ownTimeZeroGram p y).det=((D.metric p y)⁻¹) 0 0*(D.metric p y).det :=
    actualFilling_adapted_spatial_det_same_pressure _ (isUnit_iff_ne_zero.mpr n.ne)
  exact ⟨det,det.symm ▸ mul_pos_of_neg_of_neg t n⟩

theorem ActualFillingTimeInvariantMetricCoordinateBook.ownTimeZeroGramChangesByTheSameActualSpatialPullback
    (D : ActualFillingTimeInvariantMetricCoordinateBook B) (p q x : B)
    (X : x∈(D.chart p).source∩(D.chart q).source) :
    D.ownTimeZeroGram p (D.chart p x)=actualNativeSpatialMetricPull (D.ownTimeZeroGram q)
      (fun y=>D.chart q ((D.chart p).symm y)) (D.chart p x) := by
  let T := fun y=>D.chart q ((D.chart p).symm y)
  let J := actualSpatialJacobian T (D.chart p x)
  let K := actualFillingStationaryBlock J
  have map : T (D.chart p x)=D.chart q x := by
    change D.chart q ((D.chart p).symm (D.chart p x))=D.chart q x
    rw [(D.chart p).left_inv X.1]
  have E : D.metric p (D.chart p x)=K.transpose*D.metric q (D.chart q x)*K := D.covariance p q x X
  change actualFillingAdaptedSpatialMetric (D.metric p (D.chart p x))=
    J.transpose*actualFillingAdaptedSpatialMetric (D.metric q (T (D.chart p x)))*J
  rw [E,map]
  exact actualFilling_true_spatial_block_overlap J _

/-- The reference metric for the function spaces is the true
time-zero Gram. Its genuine transitions follow from the original
four-dimensional metric covariance; no reference density receipt
has been supplied independently. -/
def ActualFillingTimeInvariantMetricCoordinateBook.ownSpatialAtlas
    (D : ActualFillingTimeInvariantMetricCoordinateBook B) : ActualSpatialMetricAtlas B where
  chart := D.chart
  memSource := D.at_source
  metric := D.ownTimeZeroGram
  metricPositive := fun p y Y=>(D.ownTimeZeroGramReadsItsExactPositiveDet p y Y).2
  metricSmooth := fun p i j=>D.smooth p i.succ j.succ
  transitionDiff := fun p q x X=>(D.chart_change p q x X).differentiableAt (by simp)
  metricTransition := D.ownTimeZeroGramChangesByTheSameActualSpatialPullback

theorem ActualFillingTimeInvariantMetricCoordinateBook.ownReferenceDensityReadsTheSameFilledTimeZeroGram
    (D : ActualFillingTimeInvariantMetricCoordinateBook B) [MeasurableSpace B]
    [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
    (p : B) :
    D.ownSpatialAtlas.volume.restrict (D.chart p).source=
      (D.ownSpatialAtlas.chartVolume p).restrict (D.chart p).source :=
  D.ownSpatialAtlas.volume_read p

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualFillingTimeInvariantMetricCoordinateBook.ownSpatialAtlas
#print axioms EMClassification.Tod4.ActualFillingTimeInvariantMetricCoordinateBook.ownReferenceDensityReadsTheSameFilledTimeZeroGram
