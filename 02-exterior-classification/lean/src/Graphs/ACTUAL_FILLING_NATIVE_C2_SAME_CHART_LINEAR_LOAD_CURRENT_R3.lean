import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_CHART_LINEAR_LOAD_DEFINITION
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_CURRENT_WRITTEN_LAPLACE
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WINDOW_PRODUCTION_AND_DENSITY

/-! The actual finite-chart equation is the divergence of the
same C² height's native weighted gradient. Agreement in the
chart interiors suffices because they really cover the base. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

set_option maxHeartbeats 2450000 in
theorem actualFilling_same_chart_linear_load_is_same_C2_physical_current
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (w : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w)
    (T : ActualFillingHolderAtlas B ι) (p : ι→B) (TP : ∀ i,T.chart i=A.chart (p i))
    (u f : B→ᵇℝ) (U : ContMDiff CutModel 𝓘(ℝ) 2 (u:B→ℝ))
    (R : ActualFillingSameChartLinearLoad T (fun i=>actualFillingNativeWrittenPrincipal A H w (p i))
      (fun i=>actualFillingNativeWrittenDrift A H w (p i))
      (fun i=>actualHorizontalChartDensity (A.metric (p i))) u f) :
    (f:B→ℝ)=(actualFillingNativeC2LinearCurrent A H HC he TC w u W U).samePhysicalDiv := by
  funext x
  obtain ⟨i,ix,iy⟩ := T.cover x
  let q := p i
  let e := A.chart q
  let y := e x
  let O : Opens SpaceModel := ⟨e.target,e.open_target⟩
  let v := u∘e.symm
  let c := actualFillingNativeWrittenPrincipal A H w q
  let b := actualFillingNativeWrittenDrift A H w q
  let ρ := actualHorizontalChartDensity (A.metric q)
  let J := actualFillingNativeC2LinearCurrent A H HC he TC w u W U
  let S := fun z=>∑ j : Ix3,∑ k : Ix3,chartDirectional (endUnitAxis j)
    (fun a=>c a j k*chartDirectional (endUnitAxis k) v a) z
  have X : x∈e.source := by simpa only [e,q,←TP i] using ix
  have Y : y∈O := e.map_source X
  have vC := actualFilling_written_scalar_C2_on_same_chart e (he q) u U
  have cC (i j : Ix3) : ContDiffOn ℝ 1 (fun z=>c z i j) O :=
    (actualFilling_native_written_principal_same_density_smooth A H HC w W q (he q) i j).of_le (by simp)
  have D := actualFilling_true_written_drift_from_same_classical_equation O c cC v S vC
    (fun _ _=>rfl) y Y
  change actualNewtonMatrixContraction c (graphCoreHessian v) y=actualGraphDriftCorrectedLoad S b v y at D
  have G := R i (T.chart i x) iy
  rw [TP i] at G
  change actualNewtonMatrixContraction c (graphCoreHessian v) y=
    actualGraphDriftCorrectedLoad (fun a=>ρ a*f (e.symm a)) b v y at G
  have E := G.symm.trans D
  unfold actualGraphDriftCorrectedLoad at E
  change ρ y*f (e.symm y)-_=S y-_ at E
  rw [e.left_inv X,sub_left_inj] at E
  have d := actualFilling_native_C2_linear_current_div_reads_written_principal A H HC he TC w u W U q y Y
  have tr := J.same_written_div_on_overlap q x x ⟨X,A.memSource x⟩
  change J.writtenDiv q y=J.samePhysicalDiv x at tr
  change J.writtenDiv q y=S y/ρ y at d
  change f x=J.samePhysicalDiv x
  rw [←tr,d,←E]
  have P : ρ y≠0 := (Real.sqrt_pos.mpr (A.metricPositive q y Y)).ne'
  field_simp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_chart_linear_load_is_same_C2_physical_current
