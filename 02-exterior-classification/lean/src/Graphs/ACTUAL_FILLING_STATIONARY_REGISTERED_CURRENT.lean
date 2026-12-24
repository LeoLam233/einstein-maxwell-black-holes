import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CURRENT_COVARIANCE_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_DIVERGENCE_FIXED_MEAN_R5

/-! The exact current of one stationary spacelike graph is a
physical vector for the fixed reference density atlas. Hence
its actual written divergence lies in the original zero-mean
target, not an independently prescribed projection. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

def actualFillingRegisteredGraphCurrent
    (A : ActualSpatialMetricAtlas B)
    (G : B→Cov2) (r : B→SpaceModel→SpaceTimeModel) (p : B→GraphSlopeField) :
    B→SpaceModel→Tangent :=
  fun q y=>actualFillingFixedDensityGraphCurrent (G q) (p q) (r q y) (A.metric q y)

theorem actualFilling_registered_graph_current_same_written_overlap
    (A : ActualSpatialMetricAtlas B)
    (G : B→Cov2) (r : B→SpaceModel→SpaceTimeModel) (p : B→GraphSlopeField)
    (sym : ∀ q y,y∈(A.chart q).target→((G q (r q y))⁻¹).transpose=(G q (r q y))⁻¹)
    (n : ∀ q y,y∈(A.chart q).target→IsUnit (G q (r q y)).det)
    (P : ∀ q y,y∈(A.chart q).target→0<stationaryGraphPressure (G q) (p q) (r q y))
    (changeG : ∀ s t x,x∈(A.chart s).source∩(A.chart t).source→
      let y := A.chart s x
      let z := A.chart t x
      let J := actualSpatialJacobian (A.transition s t) y
      let C := actualFillingStationaryBlock J
      G s (r s y)=C.transpose*(G t (r t z))*C)
    (changeP : ∀ s t x,x∈(A.chart s).source∩(A.chart t).source→
      let J := actualSpatialJacobian (A.transition s t) (A.chart s x)
      p s (r s (A.chart s x))=J.transpose.mulVec (p t (r t (A.chart t x)))) :
    ∀ s t x,x∈(A.chart s).source∩(A.chart t).source→
      actualFillingRegisteredGraphCurrent A G r p s (A.chart s x)=
        actualNativeSpatialVectorPull (A.transition s t) (actualFillingRegisteredGraphCurrent A G r p t) (A.chart s x) := by
  intro s t x hx
  let y := A.chart s x
  let z := A.chart t x
  let F := A.transition s t
  let J := actualSpatialJacobian F y
  have ys := (A.chart s).map_source hx.1
  have zt := (A.chart t).map_source hx.2
  have tr : F y=z := A.transition_reads hx.1
  have hR : A.metric s y=J.transpose*(A.metric t z)*J := by
    have H := A.metricTransition s t x hx
    calc
      _=J.transpose*(A.metric t (F y))*J := H
      _=_ := congrArg (fun h : SpaceModel=>J.transpose*(A.metric t h)*J) tr
  have j : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro j0
    have D := A.metricPositive s y ys
    rw [hR,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,j0,zero_mul,zero_mul] at D
    exact (lt_irrefl _ D)
  have W := actualFilling_stationary_fixed_density_graph_current_covariance (G t) (G s) (p t) (p s)
    (r t z) (r s y) J (A.metric t z) (A.metric s y) j (n t z zt) (sym t z zt) (sym s y ys)
    (A.metricPositive t z zt) (A.metricPositive s y ys) (P t z zt) (changeG s t x hx) hR (changeP s t x hx)
  change actualFillingRegisteredGraphCurrent A G r p s y=
    (J⁻¹).mulVec (actualFillingRegisteredGraphCurrent A G r p t (F y))
  rw [tr]
  exact W

def actualFillingRegisteredPureFlux
    (A : ActualSpatialMetricAtlas B) (J : B→SpaceModel→Tangent)
    (JC : ∀ p i,ContDiffOn ℝ ∞ (fun y=>J p y i) (A.chart p).target)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (TC : ∀ s t x,x∈(A.chart s).source∩(A.chart t).source→
      ContDiffAt ℝ 2 (A.transition s t) (A.chart s x))
    (JR : ∀ s t x,x∈(A.chart s).source∩(A.chart t).source→
      J s (A.chart s x)=actualNativeSpatialVectorPull (A.transition s t) (J t) (A.chart s x)) :
    ActualWrittenSwitchedField A where
  left := fun _ _=>0
  right := fun _ _=>0
  E := fun _ _=>0
  J := J
  smoothLeft := fun _=>contDiffOn_const
  smoothRight := fun _=>contDiffOn_const
  smoothE := fun _ _=>contDiffOn_const
  smoothJ := JC
  symMetric := sym
  transitionSmooth := TC
  leftRead := fun _ _ _ _=>rfl
  rightRead := fun _ _ _ _=>rfl
  ERead := by
    intro s t x _
    simp [actualNativeSpatialVectorPull]
  JRead := JR

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_registered_graph_current_same_written_overlap
#print axioms EMClassification.Tod4.actualFillingRegisteredPureFlux
