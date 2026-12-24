import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_CURRENT_PIOLA_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GRADIENT_OVERLAP_R2

/-! Intrinsic physical cutoff of the genuinely C¹ current.
The cutoff and its derivative refer to the same original
base function in every spatial chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

def ActualFillingC1PhysicalCurrent.cutoff {A : ActualSpatialMetricAtlas B}
    (J : ActualFillingC1PhysicalCurrent A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (χ : B→ℝ) (χC : ContMDiff CutModel 𝓘(ℝ) ∞ χ) :
    ActualFillingC1PhysicalCurrent A where
  field := fun p y=>χ ((A.chart p).symm y) • J.field p y
  diff := by
    intro p i
    exact ((actualFilling_written_scalar_smooth_on_same_chart (A.chart p) (he p) χ χC).of_le
      (by simp)).mul (J.diff p i)
  chartTwo := J.chartTwo
  chartRead := by
    intro p q x hx
    let y := A.chart p x
    let z := A.chart q x
    let F := A.transition p q
    have e : F y=z := A.transition_reads hx.1
    have fp : (A.chart p).symm y=x := (A.chart p).left_inv hx.1
    have fq : (A.chart q).symm z=x := (A.chart q).left_inv hx.2
    have E := J.chartRead p q x hx
    change χ ((A.chart p).symm y) • J.field p y=
      ((actualSpatialJacobian F y)⁻¹).mulVec (χ ((A.chart q).symm (F y)) • J.field q (F y))
    change J.field p y=((actualSpatialJacobian F y)⁻¹).mulVec (J.field q (F y)) at E
    rw [fp,E,e,fq,Matrix.mulVec_smul]

set_option maxHeartbeats 1550000 in
theorem ActualFillingC1PhysicalCurrent.cutoff_same_written_product
    {A : ActualSpatialMetricAtlas B} (J : ActualFillingC1PhysicalCurrent A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (χ : B→ℝ) (χC : ContMDiff CutModel 𝓘(ℝ) ∞ χ)
    (p : B) (y : SpaceModel) (hy : y∈(A.chart p).target) :
    (J.cutoff he χ χC).writtenDiv p y=
      χ ((A.chart p).symm y)*J.writtenDiv p y+
        ∑ i : Ix3,chartDirectional (endUnitAxis i) (χ∘(A.chart p).symm) y*J.field p y i := by
  let e := A.chart p
  let c := χ∘e.symm
  let ρ := actualHorizontalChartDensity (A.metric p)
  let U := fun i z=>ρ z*J.field p z i
  have ρ₀ : ρ y≠0 := (Real.sqrt_pos.mpr (A.metricPositive p y hy)).ne'
  have cD : DifferentiableAt ℝ c y :=
    ((actualFilling_written_scalar_smooth_on_same_chart e (he p) χ χC).contDiffAt
      (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have ρD : DifferentiableAt ℝ ρ y := by
    have F := (actualMatrix_det_contDiffOn e.target (A.metric p) (A.metricSmooth p)).sqrt
      (fun z hz=>(A.metricPositive p z hz).ne')
    exact (F.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have UD (i : Ix3) : DifferentiableAt ℝ (U i) y :=
    ρD.mul (((J.diff p i).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by norm_num))
  have eJ (i : Ix3) :
      (fun z=>ρ z*(J.cutoff he χ χC).field p z i)=(fun z=>c z*U i z) := by
    funext z
    change ρ z*(c z*J.field p z i)=c z*(ρ z*J.field p z i)
    ring
  have one (i : Ix3) :
      chartDirectional (endUnitAxis i) (fun z=>ρ z*(J.cutoff he χ χC).field p z i) y=
      chartDirectional (endUnitAxis i) c y * U i y+
        c y*chartDirectional (endUnitAxis i) (U i) y := by
    rw [eJ]
    exact actual_native_spin_scalar_axis_mul c (U i) y i cD (UD i)
  change (∑ i : Ix3,chartDirectional (endUnitAxis i)
    (fun z=>ρ z*(J.cutoff he χ χC).field p z i) y)/ρ y=
    c y*((∑ i : Ix3,chartDirectional (endUnitAxis i) (U i) y)/ρ y)+
      ∑ i : Ix3,chartDirectional (endUnitAxis i) c y*J.field p y i
  apply (div_eq_iff ρ₀).mpr
  simp_rw [one]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  have E :
      (∑ i : Ix3,chartDirectional (endUnitAxis i) c y*U i y)=
        ρ y*∑ i : Ix3,chartDirectional (endUnitAxis i) c y*J.field p y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [U]
    ring
  rw [E]
  field_simp
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualFillingC1PhysicalCurrent.cutoff_same_written_product