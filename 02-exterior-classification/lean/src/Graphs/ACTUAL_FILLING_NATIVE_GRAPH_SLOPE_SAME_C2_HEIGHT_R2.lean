import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GRADIENT_OVERLAP_R2
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_REGISTERED_CURRENT
import integration_tod3.StationaryActualTimeChartBasis

/-! The slopes of the single C² graph on the filled physical
base are not separately registered fields. They are derived
from its written scalars and transform under the actual atlas
by the covector chain rule. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

def actualFillingNativeGraphSlope (A : ActualSpatialMetricAtlas B) (q : B→ℝ) :
    B→GraphSlopeField :=
  fun p x j=>chartDirectional (endUnitAxis j) (q∘(A.chart p).symm) (actualAxisRepack x).2

theorem actualFilling_native_graph_slope_C1_from_same_C2_height
    (A : ActualSpatialMetricAtlas B) (q : B→ℝ) (r : B→SpaceModel→SpaceTimeModel)
    (rR : ∀ p y,y∈(A.chart p).target→(actualAxisRepack (r p y)).2=y)
    (S : ∀ p,ContDiffOn ℝ 2 (q∘(A.chart p).symm) (A.chart p).target) :
    ∀ p j,ContDiffOn ℝ 1 (fun y=>actualFillingNativeGraphSlope A q p (r p y) j) (A.chart p).target := by
  intro p j
  have W : ContDiffOn ℝ 1 (chartDirectional (endUnitAxis j) (q∘(A.chart p).symm))
      (A.chart p).target :=
    ((S p).fderiv_of_isOpen (A.chart p).open_target (m:=1) (by norm_num)).clm_apply contDiffOn_const
  apply W.congr
  intro y hy
  change chartDirectional (endUnitAxis j) (q∘(A.chart p).symm) (actualAxisRepack (r p y)).2=
    chartDirectional (endUnitAxis j) (q∘(A.chart p).symm) y
  rw [rR p y hy]

set_option maxHeartbeats 1000000 in
theorem actualFilling_native_graph_slope_same_C2_chart_covector
    (A : ActualSpatialMetricAtlas B) (u : B→ℝ) (r : B→SpaceModel→SpaceTimeModel)
    (rR : ∀ p y,y∈(A.chart p).target→(actualAxisRepack (r p y)).2=y)
    (S : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (p q x : B) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    actualFillingNativeGraphSlope A u p (r p (A.chart p x))=
      (actualSpatialJacobian (A.transition p q) (A.chart p x)).transpose.mulVec
        (actualFillingNativeGraphSlope A u q (r q (A.chart q x))) := by
  let e := A.chart p
  let f := A.chart q
  let F := A.transition p q
  let y := e x
  let z := f x
  let v := u∘f.symm
  let w := u∘e.symm
  have zr : F y=z := A.transition_reads hx.1
  have yt : y∈e.target := e.map_source hx.1
  have zt : z∈f.target := f.map_source hx.2
  have d : DifferentiableAt ℝ v (F y) := by
    rw [zr]
    exact ((S q).contDiffAt (f.open_target.mem_nhds zt)).differentiableAt (by norm_num)
  have germ : (v∘F)=ᶠ[𝓝 y] w := by
    filter_upwards [actual_spatialAtlas_local_written_overlap A p q x hx] with l hl
    change u (f.symm (f (e.symm l)))=u (e.symm l)
    rw [f.left_inv hl.2.2]
  funext i
  have c := actual_spatial_chart_directional_chain F v y (A.transitionDiff p q x hx) d i
  have g := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) germ.fderiv_eq
  change normCutSpatialPartial (v∘F) y i=normCutSpatialPartial w y i at g
  change chartDirectional (endUnitAxis i) w (actualAxisRepack (r p y)).2 =
    ∑ j : Ix3,actualSpatialJacobian F y j i*chartDirectional (endUnitAxis j) v (actualAxisRepack (r q z)).2
  rw [rR p y yt,rR q z zt]
  change normCutSpatialPartial w y i=∑ j : Ix3,actualSpatialJacobian F y j i*normCutSpatialPartial v z j
  rw [←g]
  exact c.trans (by rw [zr])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_graph_slope_C1_from_same_C2_height
#print axioms EMClassification.Tod4.actualFilling_native_graph_slope_same_C2_chart_covector