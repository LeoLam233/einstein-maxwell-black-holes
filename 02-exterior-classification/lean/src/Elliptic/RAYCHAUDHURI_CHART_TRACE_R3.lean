import NULL_AREA_DIVERGENCE_TRACE_R2
import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5

/-! The actual chart divergence is a trace with the original
Christoffel symbols. Its differentiated trace is taken in the
same chart, and the connection commutator has zero trace. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology BigOperators ContDiff
noncomputable section

def chartCLMTrace : (SpaceTimeModel →L[ℝ] SpaceTimeModel) →L[ℝ] ℝ :=
  ∑ i : Ix4,(axisRead i).comp (ContinuousLinearMap.apply ℝ SpaceTimeModel (eAxis i))

theorem chartCLMTrace_slots (A : SpaceTimeModel →L[ℝ] SpaceTimeModel) :
    chartCLMTrace A = ∑ i : Ix4,A (eAxis i) i := by
  unfold chartCLMTrace
  simp only [sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  rfl

theorem chartCLMTrace_matrix (A : SpaceTimeModel →L[ℝ] SpaceTimeModel) :
    chartCLMTrace A = (fluxTransferMatrix A).trace := by
  rw [chartCLMTrace_slots]
  unfold Matrix.trace Matrix.diag
  exact Finset.sum_congr rfl (fun i _ => (fluxTransferMatrix_apply A i i).symm)

theorem chartCLMTrace_comp_comm (A D : SpaceTimeModel →L[ℝ] SpaceTimeModel) :
    chartCLMTrace (A.comp D) = chartCLMTrace (D.comp A) := by
  rw [chartCLMTrace_matrix,chartCLMTrace_matrix,fluxTransferMatrix_comp,fluxTransferMatrix_comp,
    Matrix.trace_mul_comm]

theorem chartCovariantVectorSlot_differentiable
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x : SpaceTimeModel)
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (hV : ContDiffAt ℝ (1+1) V x) :
    DifferentiableAt ℝ (chartCovariantVectorSlot G V) x := by
  have h₁ := (hV.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  obtain ⟨D,hD⟩ := M.Γ
  have hΓ : DifferentiableAt ℝ (chartGamma G) x := hD.differentiableAt
  have hComp : DifferentiableAt ℝ (fun y => chartGamma G y (V y)) x :=
    hΓ.clm_apply (hV.differentiableAt (by decide))
  have he : chartCovariantVectorSlot G V =ᶠ[𝓝 x]
      fun y => fderiv ℝ V y + chartGamma G y (V y) := by
    filter_upwards [near] with y hy
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ V y w + chartGamma G y w (V y) =
      fderiv ℝ V y w + chartGamma G y (V y) w
    rw [hy.torsion w (V y)]
  exact (h₁.add hComp).congr_of_eventuallyEq he

theorem chartVectorDivergence_derivative_trace
    (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel) (x w : SpaceTimeModel)
    (hA : DifferentiableAt ℝ (chartCovariantVectorSlot G V) x)
    (hV : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y) :
    fderiv ℝ (chartVectorDivergence G V) x w =
      chartCLMTrace (fderiv ℝ (chartCovariantVectorSlot G V) x w) := by
  have h : chartVectorDivergence G V =ᶠ[𝓝 x] chartCLMTrace ∘ chartCovariantVectorSlot G V := by
    filter_upwards [hV] with y hy
    rw [Function.comp_apply,chartCLMTrace_matrix]
    exact chartVectorDivergence_isTrace G V y hy
  rw [h.fderiv_eq]
  exact congrArg (fun D : SpaceTimeModel →L[ℝ] ℝ => D w)
    (chartCLMTrace.hasFDerivAt.comp x hA.hasFDerivAt).fderiv

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.chartCLMTrace_matrix
#print axioms EMClassification.Tod4.chartCLMTrace_comp_comm
#print axioms EMClassification.Tod4.chartCovariantVectorSlot_differentiable
#print axioms EMClassification.Tod4.chartVectorDivergence_derivative_trace