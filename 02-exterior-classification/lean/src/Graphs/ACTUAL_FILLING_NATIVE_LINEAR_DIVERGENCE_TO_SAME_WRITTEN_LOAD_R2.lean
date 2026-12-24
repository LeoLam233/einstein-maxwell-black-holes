import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CLASSICAL_DRIFT_EXACT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WINDOW_PRODUCTION_AND_DENSITY
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_CHART_LINEAR_LOAD_DEFINITION

/-! Convert the same physical divergence into the written
Hölder load seen by the prepared Schauder inverse. The inverse
metric and drift are precisely those of the original linear flux. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix Metric
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

set_option maxHeartbeats 1950000 in
theorem actualFilling_same_physical_linear_divergence_supplies_chart_load
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (w : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w)
    (T : ActualFillingHolderAtlas B ι) (q : ι→B) (qR : ∀ i,T.chart i=A.chart (q i))
    (u f : B→ᵇℝ) (U : ContMDiff CutModel 𝓘(ℝ) 2 (u:B→ℝ))
    (E : ∀ i y,y∈interior (T.core i)→
      f ((T.chart i).symm y)=
        (actualFillingNativeC2LinearCurrent A H HC he TC w u W U).writtenDiv (q i) y) :
    ActualFillingSameChartLinearLoad T
      (fun i=>actualFillingNativeWrittenPrincipal A H w (q i))
      (fun i=>actualFillingNativeWrittenDrift A H w (q i))
      (fun i=>actualHorizontalChartDensity (A.metric (q i))) u f := by
  intro i y Y
  let p := q i
  let c := actualFillingNativeWrittenPrincipal A H w p
  let ρ := actualHorizontalChartDensity (A.metric p)
  let O : Opens SpaceModel := ⟨interior (T.core i),isOpen_interior⟩
  let v := u∘(A.chart p).symm
  let r := fun x=>ρ x*f ((A.chart p).symm x)
  have inc (x : SpaceModel) (X : x∈O) : x∈(A.chart p).target := by
    have h := T.core_in_target i (interior_subset X)
    rwa [qR i] at h
  have vC := (actualFilling_written_scalar_C2_on_same_chart (A.chart p) (he p) (u:B→ℝ) U).mono inc
  have cC (a b : Ix3) : ContDiffOn ℝ 1 (fun x=>c x a b) O :=
    ((actualFilling_native_written_principal_same_density_smooth A H HC w W p (he p) a b).of_le (WithTop.coe_le_coe.mpr (le_top : (1:ENat)≤⊤))).mono inc
  have D (x : SpaceModel) (X : x∈O) :
      (∑ i : Ix3,∑ j : Ix3,chartDirectional (endUnitAxis i)
        (fun z=>c z i j*chartDirectional (endUnitAxis j) v z) x)=r x := by
    have read := actualFilling_native_C2_linear_current_div_reads_written_principal A H HC he TC w u W U p x (inc x X)
    have e := E i x X
    rw [qR i,read] at e
    have ρ₀ : ρ x≠0 := (Real.sqrt_pos.mpr (A.metricPositive p x (inc x X))).ne'
    have e' := (eq_div_iff ρ₀).mp e
    exact ((mul_comm (ρ x) (f ((A.chart p).symm x))).trans e').symm
  have C := actualFilling_true_written_drift_from_same_classical_equation O c cC v r vC D y Y
  rw [qR i]
  exact C

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_physical_linear_divergence_supplies_chart_load
