import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_COMPACT_DIVERGENCE_R2
import integration_tod3.PairedFluxActualIntrinsicAtlas
import integration_tod3.SpinActualSpatialPhysicalDivergence

/-! Exact Piola covariance of the original C¹ physical graph
current in the fixed volume atlas. This is the regularity
available on the full C^{2,α} domain, not just smooth heights. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

structure ActualFillingC1PhysicalCurrent (A : ActualSpatialMetricAtlas B) where
  field : B→SpaceModel→Tangent
  diff : ∀ p i,ContDiffOn ℝ 1 (fun y=>field p y i) (A.chart p).target
  chartTwo : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
    ContDiffAt ℝ 2 (A.transition p q) (A.chart p x)
  chartRead : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
    field p (A.chart p x)=actualNativeSpatialVectorPull (A.transition p q) (field q) (A.chart p x)

def ActualFillingC1PhysicalCurrent.writtenDiv {A : ActualSpatialMetricAtlas B}
    (J : ActualFillingC1PhysicalCurrent A) (p : B) (y : SpaceModel) : ℝ :=
  actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent (A.metric p) (J.field p)) y/
    actualHorizontalChartDensity (A.metric p) y

def ActualFillingC1PhysicalCurrent.samePhysicalDiv {A : ActualSpatialMetricAtlas B}
    (J : ActualFillingC1PhysicalCurrent A) (x : B) : ℝ :=
  J.writtenDiv x (A.chart x x)

set_option maxHeartbeats 1400000 in
theorem ActualFillingC1PhysicalCurrent.same_written_div_on_overlap
    {A : ActualSpatialMetricAtlas B} (J : ActualFillingC1PhysicalCurrent A)
    (p q x : B) (h : x∈(A.chart p).source∩(A.chart q).source) :
    J.writtenDiv p (A.chart p x)=J.writtenDiv q (A.chart q x) := by
  let y := A.chart p x
  let z := A.chart q x
  let F := A.transition p q
  let G := actualNativeSpatialMetricPull (A.metric q) F
  let V := actualNativeSpatialVectorPull F (J.field q)
  let ρ := actualHorizontalChartDensity G
  let ρp := actualHorizontalChartDensity (A.metric p)
  let ρq := actualHorizontalChartDensity (A.metric q)
  have Fz : F y=z := A.transition_reads h.1
  have Pt := (A.chart p).map_source h.1
  have Qt := (A.chart q).map_source h.2
  have base := actual_spatialAtlas_local_written_overlap A p q x h
  have g (a : SpaceModel) (ha : a∈(A.chart p).target) : A.chart p ((A.chart p).symm a)=a :=
    (A.chart p).right_inv ha
  have hG : G=ᶠ[𝓝 y] A.metric p := base.mono (fun a ha=>by
    have E := A.metricTransition p q ((A.chart p).symm a) ha.2
    rw [g a ha.1] at E
    exact E.symm)
  have hV : V=ᶠ[𝓝 y] J.field p := base.mono (fun a ha=>by
    have E := J.chartRead p q ((A.chart p).symm a) ha.2
    rw [g a ha.1] at E
    exact E.symm)
  have ρR : ρ y=ρp y := congrArg (fun M : Matrix Ix3 Ix3 ℝ=>Real.sqrt M.det) hG.self_of_nhds
  have ρp₀ : 0<ρp y := Real.sqrt_pos.mpr (A.metricPositive p y Pt)
  have ρq₀ : 0<ρq z := Real.sqrt_pos.mpr (A.metricPositive q z Qt)
  have vol := actual_native_spatial_same_volume_density (A.metric q) F y
    (show 0≤(A.metric q (F y)).det from Fz.symm ▸ (A.metricPositive q z Qt).le)
  change ρ y = |(fderiv ℝ F y).det| * ρq (F y) at vol
  rw [ρR,Fz] at vol
  have nz : (actualSpatialJacobian F y).det≠0 := by
    intro h0
    have d0 := (actual_spatial_transfer_det (fderiv ℝ F y)).symm.trans h0
    rw [d0,abs_zero,zero_mul] at vol
    exact ρp₀.ne' vol
  have posG : ∀ᶠ a in 𝓝 y,0≤(A.metric q (F a)).det := base.mono (fun a ha=>
    (A.metricPositive q _ ((A.chart q).map_source ha.2.2)).le)
  have rhoDiff : DifferentiableAt ℝ ρq z := by
    have Z := (actualMatrix_det_contDiffOn (A.chart q).target (A.metric q) (A.metricSmooth q)).sqrt
      (fun y hy=>(A.metricPositive q y hy).ne')
    exact (Z.contDiffAt ((A.chart q).open_target.mem_nhds Qt)).differentiableAt (by simp)
  have jd (i : Ix3) : DifferentiableAt ℝ
      (fun a=>actualNativeSpatialVolumeCurrent (A.metric q) (J.field q) a i) (F y) := by
    rw [Fz]
    exact rhoDiff.mul (((J.diff q i).contDiffAt ((A.chart q).open_target.mem_nhds Qt)).differentiableAt (by norm_num))
  have C := actual_native_physical_density_Divergence_rechart (A.metric q) F (J.field q) y
    (J.chartTwo p q x h) nz posG jd
  have dEq :
      actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent G V) y=
        actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent (A.metric p) (J.field p)) y := by
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_congr rfl
    intro i _
    have E : (fun b=>actualNativeSpatialVolumeCurrent G V b i)=ᶠ[𝓝 y]
        (fun b=>actualNativeSpatialVolumeCurrent (A.metric p) (J.field p) b i) :=
      (hG.and hV).mono (fun a ha=>by
        change actualHorizontalChartDensity G a*V a i=actualHorizontalChartDensity (A.metric p) a*J.field p a i
        exact congrArg₂ (fun (R : Matrix Ix3 Ix3 ℝ) (Q : Tangent)=>Real.sqrt R.det*Q i) ha.1 ha.2)
    exact congrArg (fun d : SpaceModel→L[ℝ]ℝ=>d (endUnitAxis i)) E.fderiv_eq
  rw [dEq,Fz] at C
  change actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent (A.metric p) (J.field p)) y/ρp y=
    actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent (A.metric q) (J.field q)) z/ρq z
  rw [C]
  apply (div_eq_div_iff ρp₀.ne' ρq₀.ne').mpr
  rw [vol]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingC1PhysicalCurrent.same_written_div_on_overlap