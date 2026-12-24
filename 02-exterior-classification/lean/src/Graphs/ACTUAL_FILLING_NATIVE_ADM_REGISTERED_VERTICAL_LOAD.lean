import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_VERTICAL_RAY_SAME_FAMILY_R3

/-! The actual derivative of the registered ADM residual has
the same physical coordinates and unprojected vertical load.
This leaf does not elaborate the elliptic inverse type. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace MeasureTheory ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak EMClassification.Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [Fintype ι]

set_option maxHeartbeats 2700000 in
theorem actualFilling_native_registered_vertical_partial_reads_same_linear_load
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (D : ActualFillingNativeADMAtlas A)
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
    (S : (ℝ×ActualFillingNormalizedHolderDomain T α x₀)→ActualFillingC2RegisteredGraphData A)
    (N : ∀ᶠ p in 𝓝 (s,u),((F p).val.1:B→ℝ)=(S p).residual ∧
      (S p).G=D.metricAt p.1 ∧ (S p).read=actualFillingNativeADMRead ∧
        (S p).slope=actualFillingNativeGraphSlope A p.2.val.1)
    (sameH : ∀ p y,y∈(A.chart p).target→H.metric p y=
      actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric ((S (s,u)).G p ((S (s,u)).read p y))
        (WithLp.toLp 2 ((S (s,u)).slope p ((S (s,u)).read p y)))))
    (sameW : ∀ p y,y∈(A.chart p).target→w ((A.chart p).symm y)=
      Real.sqrt (H.metric p y).det/Real.sqrt (A.metric p y).det*
        (stationaryGraphPressure ((S (s,u)).G p) ((S (s,u)).slope p) ((S (s,u)).read p y))⁻¹) :
    ∀ v : ActualFillingNormalizedHolderDomain T α x₀,
      ActualFillingSameChartLinearLoad T
        (fun i=>actualFillingNativeWrittenPrincipal A H w (q i))
        (fun i=>actualFillingNativeWrittenDrift A H w (q i))
        (fun i=>actualHorizontalChartDensity (A.metric (q i))) v.val.1 (L (0,v)).val.1 := by
  have Nh : ∀ᶠ p in 𝓝 (s,u),(S p).G=D.metricAt p.1 ∧
      (S p).read=actualFillingNativeADMRead ∧ (S p).slope=actualFillingNativeGraphSlope A p.2.val.1 :=
    N.mono (fun _ R=>R.2)
  have Fh : ∀ᶠ p in 𝓝 (s,u),((F p).val.1:B→ℝ)=(S p).residual := N.mono (fun _ R=>R.1)
  have ray := actualFilling_native_same_ADM_registration_pays_actual_vertical_height_ray A D T α x₀ S s u Nh
  have read (p : B) (y : SpaceModel) (_ : y∈(A.chart p).target) :
      (actualAxisRepack ((S (s,u)).read p y)).2=y := by
    rw [Nh.self_of_nhds.2.1,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  exact actualFilling_native_Banach_height_partial_is_same_physical_written_load
    A H HC he TC w W T q qR hq α α₀ x₀ m F L s u DF S Fh ray.2 ray.1 read sameH sameW

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_registered_vertical_partial_reads_same_linear_load
