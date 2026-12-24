import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_INDUCED_METRIC_ATLAS_OVERLAP_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_REGISTERED_PRESSURE_COVARIANCE_R4

/-! Produce the actual smooth induced spatial-metric atlas from
the real stationary spacelike graph. Its determinant and overlap
are exact, and no arbitrary auxiliary metric is selected. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.StationaryTransform EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

def ActualFillingC2RegisteredGraphData.writtenInducedMetric
    {A : ActualSpatialMetricAtlas B} (U : ActualFillingC2RegisteredGraphData A)
    (p : B) (y : SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (U.G p (U.read p y)) (U.slope p (U.read p y)))

theorem ActualFillingC2RegisteredGraphData.written_induced_det_is_same_pressure
    {A : ActualSpatialMetricAtlas B} (U : ActualFillingC2RegisteredGraphData A)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
    (U.writtenInducedMetric p y).det=(-((U.G p (U.read p y)).det))*U.writtenPressure p y := by
  let G := U.G p (U.read p y)
  let P := U.slope p (U.read p y)
  let K := actualFillingGraphShearedMetric G P
  have d := (actualFilling_graph_shear_pressure_no_rescale G P
    (isUnit_iff_ne_zero.mpr (U.negative p y Y).ne)).1
  have L := actualFilling_adapted_spatial_det_same_pressure K
    (isUnit_iff_ne_zero.mpr (d.symm ▸ (U.negative p y Y).ne))
  have I := (actualFilling_actual_graph_shear_inverse_physical_slots G P
    (isUnit_iff_ne_zero.mpr (U.negative p y Y).ne) (U.inverseSymmetric p y Y)).1
  change (actualFillingAdaptedSpatialMetric K).det=(-G.det) * stationaryGraphPressure (U.G p) (U.slope p) (U.read p y)
  rw [L,d]
  change K⁻¹ 0 0*G.det=(-G.det)*_
  rw [I]
  change (G⁻¹ 0 0-2*(∑ j : Ix3,G⁻¹ 0 j.succ*P j)+
    (∑ i : Ix3,∑ j : Ix3,G⁻¹ i.succ j.succ*P i*P j))*G.det=
      (-G.det)*(0-G⁻¹ 0 0+2*(∑ j : Ix3,G⁻¹ 0 j.succ*P j)-
        (∑ i : Ix3,∑ j : Ix3,G⁻¹ i.succ j.succ*P i*P j))
  ring

theorem ActualFillingC2RegisteredGraphData.written_induced_metric_same_atlas
    {A : ActualSpatialMetricAtlas B} (U : ActualFillingC2RegisteredGraphData A)
    (p q x : B) (X : x∈(A.chart p).source∩(A.chart q).source) :
    U.writtenInducedMetric p (A.chart p x)=
      actualNativeSpatialMetricPull (U.writtenInducedMetric q) (A.transition p q) (A.chart p x) := by
  let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
  let y := A.chart p x
  let z := A.chart q x
  let G := U.G p (U.read p y)
  let H := U.G q (U.read q z)
  let a := U.slope p (U.read p y)
  let b := U.slope q (U.read q z)
  have E := actualFilling_true_height_shear_overlap J G H a b
    (U.metricChange p q x X) (U.slopeChange p q x X)
  change actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric G a)=
    J.transpose*U.writtenInducedMetric q (A.transition p q y)*J
  rw [A.transition_reads X.1,E,actualFilling_true_spatial_block_overlap]
  rfl

theorem ActualFillingC2RegisteredGraphData.written_induced_metric_smooth
    {A : ActualSpatialMetricAtlas B} (U : ActualFillingC2RegisteredGraphData A)
    (S : ∀ p i,ContDiffOn ℝ ∞ (fun y=>U.slope p (U.read p y) i) (A.chart p).target)
    (p : B) (i j : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>U.writtenInducedMetric p y i j) (A.chart p).target := by
  let O := (A.chart p).target
  let g := fun y=>U.G p (U.read p y)
  let a := fun y=>U.slope p (U.read p y)
  let T := actualFillingGraphTimeDirection
  let c := fun y=>actualFillingHeightShear (a y)
  have hc (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>c y i j) O := by
    have E : (fun y=>c y i j)=(fun y=>(1:Matrix Ix4 Ix4 ℝ) i j+T i*actualFillingGraphSlopeCovector (a y) j) := by
      funext y
      simp [c,actualFillingHeightShear,actualRankA,T,rankTerm_slot]
    have P : ContDiffOn ℝ ∞ (fun y=>actualFillingGraphSlopeCovector (a y) j) O := by
      refine Fin.cases ?_ (fun k=>?_) j
      · exact contDiffOn_const
      · exact S p k
    rw [E]
    exact contDiffOn_const.add ((contDiffOn_const (c:=T i)).mul P)
  have sumC (f : Ix4→SpaceModel→ℝ) (F : ∀ k,ContDiffOn ℝ ∞ (f k) O) :
      ContDiffOn ℝ ∞ (fun x=>∑ k : Ix4,f k x) O := by
    simpa only [Fin.sum_univ_four] using (((F 0).add (F 1)).add (F 2)).add (F 3)
  let M := fun y=>(c y).transpose*g y
  have m (i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>M y i j) O := by
    change ContDiffOn ℝ ∞ (fun y=>∑ k : Ix4,c y k i*g y k j) O
    exact sumC _ (fun k=>(hc k i).mul (U.metricSmooth p k j))
  have eq : (fun y=>U.writtenInducedMetric p y i j)=
      fun y=>∑ k : Ix4,M y i.succ k*c y k j.succ := by
    funext y
    change ((1:ℝ) • (M y*c y)) i.succ j.succ=_
    rw [one_smul]
    rfl
  rw [eq]
  exact sumC _ (fun k=>(m i.succ k).mul (hc k j.succ))

def ActualFillingC2RegisteredGraphData.inducedSpatialAtlas
    {A : ActualSpatialMetricAtlas B} (U : ActualFillingC2RegisteredGraphData A)
    (S : ∀ p i,ContDiffOn ℝ ∞ (fun y=>U.slope p (U.read p y) i) (A.chart p).target) :
    ActualSpatialMetricAtlas B where
  chart := A.chart
  memSource := A.memSource
  metric := U.writtenInducedMetric
  metricPositive := fun p y Y=>by
    rw [U.written_induced_det_is_same_pressure p y Y]
    exact mul_pos (neg_pos.mpr (U.negative p y Y)) (U.pressure p y Y)
  metricSmooth := U.written_induced_metric_smooth S
  transitionDiff := A.transitionDiff
  metricTransition := U.written_induced_metric_same_atlas

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.written_induced_det_is_same_pressure
#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.inducedSpatialAtlas
