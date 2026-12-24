import TOD2_NORM_ANALYSIS_ACTUAL_EUCLIDEAN_FINITE_AXIS_DERIVATIVE_R4
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Passing a genuine local parameter derivative under an integral:
the finite coordinate bounds buy a uniform norm bound for the same
Fréchet map (the measure is on source points, not evaluation points). -/
namespace EMClassification
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_axis_covector_measurable
    {α:Type*} [MeasurableSpace α] (g:α→Ix3→ℝ) (G:∀i,Measurable (fun y=>g y i)) :
    Measurable (fun y=>normActualAxisCovector (g y)) := by
  unfold normActualAxisCovector
  exact Finset.measurable_sum _ (fun i _=>(G i).smul measurable_const)

theorem norm_actual_axis_covector_op_bound
    (a:Ix3→ℝ) (B:ℝ) (H:∀i,|a i|≤B) :
    ‖normActualAxisCovector a‖≤(∑i:Ix3,‖normActualEuclideanAxisProjection i‖)*B := by
  unfold normActualAxisCovector
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (H i) (norm_nonneg _)

theorem norm_actual_parametric_integral_from_domination_of_true_axes
    {α:Type*} [MeasurableSpace α] (μ:Measure α)
    (O:Set SpaceModel) (o:IsOpen O) (K:SpaceModel→α→ℝ)
    (G:SpaceModel→α→Ix3→ℝ) (B:α→ℝ)
    (Km:∀x,Measurable (K x)) (Gm:∀x i,Measurable (fun y=>G x y i))
    (I:∀x∈O,Integrable (K x) μ) (BI:Integrable B μ)
    (HB:∀y,∀x∈O,∀i,|G x y i|≤B y)
    (F:∀y,∀x∈O,∃ D:SpaceModel→L[ℝ]ℝ,HasFDerivAt (fun z=>K z y) D x ∧
      ∀i,D (endUnitAxis i)=G x y i)
    (x:SpaceModel) (hx:x∈O) :
    HasFDerivAt (fun z=>∫ y,K z y ∂μ) (∫ y,normActualAxisCovector (G x y) ∂μ) x := by
  let C := ∑i:Ix3,‖normActualEuclideanAxisProjection i‖
  have dF (y:α) (z:SpaceModel) (hz:z∈O) :
      HasFDerivAt (fun w=>K w y) (normActualAxisCovector (G z y)) z := by
    obtain ⟨D,dD,DE⟩ := F y z hz
    have e : normActualAxisCovector (G z y)=D := by
      rw [←norm_actual_axis_covector_reads_same_CLM D]
      congr 1
      exact funext (fun i=>(DE i).symm)
    rwa [e]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (o.mem_nhds hx)
    (Eventually.of_forall fun z=>(Km z).aestronglyMeasurable) (I x hx)
    ((norm_actual_axis_covector_measurable (G x) (Gm x)).aestronglyMeasurable)
    (Eventually.of_forall fun y z hz=>norm_actual_axis_covector_op_bound _ _ (HB y z hz))
    (BI.const_mul C) (Eventually.of_forall dF)

end
end EMClassification
#print axioms EMClassification.norm_actual_axis_covector_op_bound
#print axioms EMClassification.norm_actual_parametric_integral_from_domination_of_true_axes
