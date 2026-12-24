import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_LINEAR_PHYSICAL_CURRENT
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_STRONG_BUFFER_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CLASSICAL_DRIFT_EXACT_R2

/-! No partition caveat remains for the strong classical
equation. The partition serves only to prove it in one
buffer at each point. The divergence of the true physical
current then gives the same equation on every original chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

theorem actualFilling_native_C2_linear_current_div_reads_written_principal
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p s x,x∈(A.chart p).source∩(A.chart s).source→
      ContDiffAt ℝ 2 (A.transition p s) (A.chart p x))
    (w u : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w) (U : ContMDiff CutModel 𝓘(ℝ) 2 u)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
    let c := fun i j z=>actualFillingNativeWrittenPrincipal A H w p z i j
    (actualFillingNativeC2LinearCurrent A H HC he TC w u W U).writtenDiv p y=
      (∑ i : Ix3,∑ j : Ix3,chartDirectional (endUnitAxis i)
        (fun z=>c i j z*chartDirectional (endUnitAxis j) (u∘(A.chart p).symm) z) y)/
        actualHorizontalChartDensity (A.metric p) y := by
  intro c
  let ρ := actualHorizontalChartDensity (A.metric p)
  let q := u∘(A.chart p).symm
  let v := actualFillingNativeLinearPhysicalFlux A H w u p
  let I := actualFillingNativeC2LinearCurrent A H HC he TC w u W U
  change actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent (A.metric p) (I.field p)) y/ρ y=_
  congr 1
  unfold actualSpatialCoordinateDivergence
  apply Finset.sum_congr rfl
  intro i _
  have f (z : SpaceModel) : ρ z*v z i=
      ∑ j : Ix3,c i j z*chartDirectional (endUnitAxis j) q z := by
    change ρ z*(w ((A.chart p).symm z)*∑ j : Ix3,((H.metric p z)⁻¹) i j*
      chartDirectional (endUnitAxis j) q z)=_
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _=(ρ z*w ((A.chart p).symm z))*((H.metric p z)⁻¹) i j*
      chartDirectional (endUnitAxis j) q z
    ring
  change chartDirectional (endUnitAxis i) (fun z=>ρ z*v z i) y=_
  rw [show (fun z=>ρ z*v z i)=(fun z=>∑ j : Ix3,c i j z*chartDirectional (endUnitAxis j) q z)
    from funext f]
  have d (j : Ix3) : DifferentiableAt ℝ (fun z=>c i j z*chartDirectional (endUnitAxis j) q z) y := by
    have C := actualFilling_native_written_principal_same_density_smooth A H HC w W p (he p) i j
    have qC := actualFilling_written_scalar_C2_on_same_chart (A.chart p) (he p) u U
    have b : ContDiffOn ℝ 1 (chartDirectional (endUnitAxis j) q) (A.chart p).target :=
      (qC.fderiv_of_isOpen (A.chart p).open_target (m:=1) (by norm_num)).clm_apply contDiffOn_const
    exact (((C.of_le (by simp)).mul b).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by norm_num)
  have E : (fderiv ℝ (fun z=>∑ j : Ix3,c i j z*chartDirectional (endUnitAxis j) q z) y)=
      ∑ j : Ix3,fderiv ℝ (fun z=>c i j z*chartDirectional (endUnitAxis j) q z) y :=
    fderiv_fun_sum (fun j _=>d j)
  change (fderiv ℝ (fun z=>∑ j : Ix3,c i j z*chartDirectional (endUnitAxis j) q z) y) (endUnitAxis i)=
    ∑ j : Ix3,(fderiv ℝ (fun z=>c i j z*chartDirectional (endUnitAxis j) q z) y) (endUnitAxis i)
  rw [E,_root_.sum_apply]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_C2_linear_current_div_reads_written_principal