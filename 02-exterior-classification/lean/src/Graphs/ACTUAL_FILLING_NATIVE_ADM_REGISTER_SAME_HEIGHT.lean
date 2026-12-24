import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_ACTUAL_ATLAS_METRIC_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GRAPH_SLOPE_SAME_C2_HEIGHT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_REGISTERED_PRESSURE_COVARIANCE_R4

/-! The ADM deformation of the same physical compact filling
and the same C² height produce directly the registered original
nonlinear equation. There is no independently registered slope. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.SpinClifford
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

structure ActualFillingNativeADMAtlas (A : ActualSpatialMetricAtlas B) where
  metric : B→SpaceModel→Matrix Ix4 Ix4 ℝ
  shift : B→SpaceModel→Ix3→ℝ
  smoothMetric : ∀ b i j,ContDiffOn ℝ ∞ (fun x=>metric b x i j) (A.chart b).target
  smoothShift : ∀ b i,ContDiffOn ℝ ∞ (fun x=>shift b x i) (A.chart b).target
  negative : ∀ b x,x∈(A.chart b).target→(metric b x).det<0
  symmetric : ∀ b x,x∈(A.chart b).target→(metric b x).transpose=metric b x
  transitionC2 : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
    ContDiffAt ℝ 2 (A.transition p q) (A.chart p x)
  metricChange : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
    let C := actualFillingStationaryBlock (actualSpatialJacobian (A.transition p q) (A.chart p x))
    metric p (A.chart p x)=C.transpose*metric q (A.chart q x)*C
  shiftChange : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
    let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
    J.mulVec (shift p (A.chart p x))=shift q (A.chart q x)

def actualFillingNativeADMRead (_ : B) (y : SpaceModel) : SpaceTimeModel := actualAxisRepack.symm (0,y)

def ActualFillingNativeADMAtlas.metricAt {A : ActualSpatialMetricAtlas B}
    (D : ActualFillingNativeADMAtlas A) (s : ℝ) (p : B) : Cov2 :=
  fun z=>actualFillingADMShiftMatrix (D.metric p (actualAxisRepack z).2) (D.shift p (actualAxisRepack z).2) s

theorem actualFilling_native_ADM_metric_reads_same_spatial_slot
    {A : ActualSpatialMetricAtlas B} (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p : B) (y : SpaceModel) :
    D.metricAt s p (actualFillingNativeADMRead p y)=actualFillingADMShiftMatrix (D.metric p y) (D.shift p y) s := by
  unfold ActualFillingNativeADMAtlas.metricAt actualFillingNativeADMRead
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem actualFilling_native_ADM_metric_same_negative_and_symmetric
    {A : ActualSpatialMetricAtlas B} (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
    let g := D.metricAt s p (actualFillingNativeADMRead p y)
    g.det<0 ∧ (g⁻¹).transpose=g⁻¹ := by
  intro g
  have H : g=actualFillingADMShiftMatrix (D.metric p y) (D.shift p y) s :=
    actualFilling_native_ADM_metric_reads_same_spatial_slot D s p y
  have N := D.negative p y Y
  have J := (actualFilling_shift_same_true_density_and_inverse_time_slot (D.metric p y) (D.shift p y) s
    (isUnit_iff_ne_zero.mpr N.ne)).1
  have sym : g.transpose=g := by
    rw [H]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p y Y,Matrix.mul_assoc]
  refine ⟨by rw [H,J];exact N,?_⟩
  rw [Matrix.transpose_nonsing_inv,sym]

theorem ActualFillingNativeADMAtlas.same_metric_overlap
    {A : ActualSpatialMetricAtlas B} (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p q x : B) (X : x∈(A.chart p).source∩(A.chart q).source) :
    let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
    let C := actualFillingStationaryBlock J
    D.metricAt s p (actualFillingNativeADMRead p (A.chart p x))=
      C.transpose*(D.metricAt s q (actualFillingNativeADMRead q (A.chart q x)))*C := by
  intro J C
  rw [actualFilling_native_ADM_metric_reads_same_spatial_slot,
    actualFilling_native_ADM_metric_reads_same_spatial_slot]
  exact actualFilling_ADM_family_same_stationary_metric_across_spatial_charts J _ _ _ _ s
    (D.metricChange p q x X) (D.shiftChange p q x X)

def ActualFillingNativeADMAtlas.registerSameHeight
    {A : ActualSpatialMetricAtlas B} (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (u : B→ℝ)
    (U : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : ∀ p y,y∈(A.chart p).target→0<stationaryGraphPressure (D.metricAt s p)
      (actualFillingNativeGraphSlope A u p) (actualFillingNativeADMRead p y)) :
    ActualFillingC2RegisteredGraphData A where
  G := D.metricAt s
  read := actualFillingNativeADMRead
  slope := actualFillingNativeGraphSlope A u
  metricSmooth := by
    intro p i j
    have E := actualFilling_ADM_shear_reads_smooth_stationary_field
      ⟨(A.chart p).target,(A.chart p).open_target⟩ (D.metric p) (D.shift p) (D.smoothMetric p) (D.smoothShift p) s i j
    exact E.congr (fun x _=>congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m i j)
      (actualFilling_native_ADM_metric_reads_same_spatial_slot D s p x))
  slopeC1 := actualFilling_native_graph_slope_C1_from_same_C2_height A u actualFillingNativeADMRead
    (fun _ y _=>by rw [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]) U
  negative := fun p y Y=>(actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y Y).1
  inverseSymmetric := fun p y Y=>(actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y Y).2
  pressure := P
  transitionC2 := D.transitionC2
  metricChange := D.same_metric_overlap s
  slopeChange := actualFilling_native_graph_slope_same_C2_chart_covector A u actualFillingNativeADMRead
    (fun _ y _=>by rw [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]) U

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_ADM_metric_same_negative_and_symmetric
#print axioms EMClassification.Tod4.ActualFillingNativeADMAtlas.registerSameHeight
