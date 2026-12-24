import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PHYSICAL_RESIDUAL_ALONG_SAME_HEIGHT_RAY
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HEIGHT_PARTIAL_PHYSICAL_EVAL_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_GLOBAL_C2_FROM_CARRIER_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LINEAR_DIVERGENCE_TO_SAME_WRITTEN_LOAD_R2

/-! Read the actual Banach derivative of the same compact graph
equation at one real chart point, and identify the resulting
height-part exactly with the original physical linear load. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix Metric ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak EMClassification.Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [Fintype ι]

set_option maxRecDepth 3900
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency true in
theorem actualFilling_native_Banach_height_partial_is_same_physical_written_load
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (w : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w)
    (T : ActualFillingHolderAtlas B ι) (q : ι→B) (qR : ∀ i,T.chart i=A.chart (q i))
    (hq : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source)
    (α : ℝ) (α₀ : 0<α) (x₀ : B) (m : (B→ᵇℝ)→L[ℝ]ℝ)
    (F : (ℝ×ActualFillingNormalizedHolderDomain T α x₀)→ActualFillingNormalizedHolderRange T α m)
    (L : (ℝ×ActualFillingNormalizedHolderDomain T α x₀)→L[ℝ]ActualFillingNormalizedHolderRange T α m)
    (s : ℝ) (u : ActualFillingNormalizedHolderDomain T α x₀) (DF : HasStrictFDerivAt F L (s,u))
    (R : (ℝ×ActualFillingNormalizedHolderDomain T α x₀)→ActualFillingC2RegisteredGraphData A)
    (hF : ∀ᶠ v in 𝓝 (s,u),((F v).val.1:B→ℝ)=(R v).residual)
    (phase : ∀ (v : ActualFillingNormalizedHolderDomain T α x₀),∀ᶠ t : ℝ in 𝓝 0,
      (R (actualFillingVerticalHeightTrial s u v t)).G=(R (s,u)).G ∧ (R (actualFillingVerticalHeightTrial s u v t)).read=(R (s,u)).read ∧
      (R (actualFillingVerticalHeightTrial s u v t)).slope=actualFillingNativeGraphSlope A (fun x=>u.val.1 x+t*v.val.1 x))
    (S : (R (s,u)).slope=actualFillingNativeGraphSlope A u.val.1)
    (read : ∀ p y,y∈(A.chart p).target→(actualAxisRepack ((R (s,u)).read p y)).2=y)
    (sameH : ∀ p y,y∈(A.chart p).target→H.metric p y=
      actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric ((R (s,u)).G p ((R (s,u)).read p y))
        (WithLp.toLp 2 ((R (s,u)).slope p ((R (s,u)).read p y)))))
    (sameW : ∀ p y,y∈(A.chart p).target→w ((A.chart p).symm y)=
      Real.sqrt (H.metric p y).det/Real.sqrt (A.metric p y).det*
        (stationaryGraphPressure ((R (s,u)).G p) ((R (s,u)).slope p) ((R (s,u)).read p y))⁻¹) :
    ∀ v : ActualFillingNormalizedHolderDomain T α x₀,
      ActualFillingSameChartLinearLoad T
        (fun i=>actualFillingNativeWrittenPrincipal A H w (q i))
        (fun i=>actualFillingNativeWrittenDrift A H w (q i))
        (fun i=>actualHorizontalChartDensity (A.metric (q i))) v.val.1 (L (0,v)).val.1 := by
  intro v
  have U := actualFilling_holder_carrier_is_same_physical_C2_height T α α₀ hq x₀ u
  have V := actualFilling_holder_carrier_is_same_physical_C2_height T α α₀ hq x₀ v
  let h : ℝ→ℝ×ActualFillingNormalizedHolderDomain T α x₀ := actualFillingVerticalHeightTrial s u v
  have ev : ∀ᶠ t in 𝓝 0,((F (h t)).val.1:B→ℝ)=(R (h t)).residual :=
    (actualFillingVerticalHeightTrial_limit s u v).eventually hF
  refine actualFilling_same_physical_linear_divergence_supplies_chart_load A H HC he TC w W T q qR
    v.val.1 (L (0,v)).val.1 V ?_
  intro i y Y
  let p := q i
  have Y' : y∈(A.chart p).target := by
    have r := T.core_in_target i (interior_subset Y)
    rwa [qR i] at r
  let x := (A.chart p).symm y
  let C' := actualFillingNativeC2LinearCurrent A H HC he TC w v.val.1 W V
  let g := fun t=> (R (h t)).residual x
  let J := actualFillingNativeRangePhysicalEval T α m x
  have D : HasDerivAt g (C'.writtenDiv p y) 0 :=
    actualFilling_physical_height_ray_residual_derivative_same_current A H HC he TC w v.val.1 u.val.1
      W V U (R (s,u)) (R∘h) S (phase v) read sameH sameW p y Y'
  have Eq : (fun t=>J (F (actualFillingVerticalHeightTrial s u v t)))=ᶠ[𝓝 (0:ℝ)] g := by
    filter_upwards [ev] with t e
    rw [actualFillingNativeRangePhysicalEval_reads_same]
    exact congrFun e x
  have F' : J (L (0,v))=C'.writtenDiv p y := actualFilling_native_scalar_partial_reads_same_actual_vertical_variation
    F L J s u v DF g (C'.writtenDiv p y) D Eq
  rw [qR i]
  rw [actualFillingNativeRangePhysicalEval_reads_same] at F'
  exact F'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_Banach_height_partial_is_same_physical_written_load
