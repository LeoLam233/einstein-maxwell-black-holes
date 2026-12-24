import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_REGISTERED_C2_RESIDUAL_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_CURRENT_PIOLA_R2

/-! The same original physical divergence of the registered C¹
current is continuous. This lets the actual Hölder chart value
agree on the entire closed core after proving it on the interior. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

theorem ActualFillingC1PhysicalCurrent.writtenDiv_continuousOn_same_open_chart
    {A : ActualSpatialMetricAtlas B} (J : ActualFillingC1PhysicalCurrent A) (p : B) :
    ContinuousOn (J.writtenDiv p) (A.chart p).target := by
  let O := (A.chart p).target
  let ρ := actualHorizontalChartDensity (A.metric p)
  have ρS : ContDiffOn ℝ ∞ ρ O :=
    (actualMatrix_det_contDiffOn O (A.metric p) (A.metricSmooth p)).sqrt
      (fun y Y=>(A.metricPositive p y Y).ne')
  have F (i : Ix3) : ContDiffOn ℝ 1 (fun y=>ρ y*J.field p y i) O :=
    (ρS.of_le (by simp)).mul (J.diff p i)
  have D (i : Ix3) : ContinuousOn
      (chartDirectional (endUnitAxis i) (fun y=>ρ y*J.field p y i)) O := by
    have E := (F i).fderiv_of_isOpen (A.chart p).open_target (m:=0) (by simp)
    exact E.continuousOn.clm_apply continuousOn_const
  have H : ContinuousOn (fun x=>∑ i : Ix3,chartDirectional (endUnitAxis i)
      (fun y=>ρ y*J.field p y i) x) O :=
    continuousOn_finsetSum _ (fun i _=>D i)
  change ContinuousOn (J.writtenDiv p) O
  refine (H.div ρS.continuousOn (fun y Y=>(Real.sqrt_pos.mpr (A.metricPositive p y Y)).ne')).congr ?_
  intro y Y
  unfold ActualFillingC1PhysicalCurrent.writtenDiv actualSpatialCoordinateDivergence
  rfl

theorem ActualFillingC1PhysicalCurrent.samePhysicalDiv_continuous
    {A : ActualSpatialMetricAtlas B} (J : ActualFillingC1PhysicalCurrent A) :
    Continuous J.samePhysicalDiv := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := A.chart x
  have X := A.memSource x
  have h : J.samePhysicalDiv=ᶠ[𝓝 x] J.writtenDiv x∘e := by
    filter_upwards [e.open_source.eventually_mem X] with y Y
    exact J.same_written_div_on_overlap y x y ⟨A.memSource y,Y⟩
  have C : ContinuousAt (J.writtenDiv x∘e) x :=
    ((J.writtenDiv_continuousOn_same_open_chart x).continuousAt (e.open_target.mem_nhds (e.map_source X))).comp
      (e.continuousOn.continuousAt (e.open_source.mem_nhds X))
  exact C.congr_of_eventuallyEq h

theorem ActualFillingC2RegisteredGraphData.residual_continuous_same_physical_field
    {A : ActualSpatialMetricAtlas B} (J : ActualFillingC2RegisteredGraphData A) : Continuous J.residual :=
  J.current.samePhysicalDiv_continuous

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.residual_continuous_same_physical_field