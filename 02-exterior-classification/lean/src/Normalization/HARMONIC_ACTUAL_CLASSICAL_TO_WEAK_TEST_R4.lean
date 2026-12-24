import integration_tod3.SpinActualWeakDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The real classical derivative of the same potential is its
tested weak derivative. Compact support is on the original open
chart, so no behavior of the physical coefficient outside that
chart is required. -/
namespace EMClassification
open Set Filter MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem norm_actual_classical_chart_derivative_is_same_weak
    (μ:Measure E) [μ.IsAddHaarMeasure] (O:Opens E)
    (u g:E→ℝ) (v:E)
    (U:∀x∈O,DifferentiableAt ℝ u x) (Ui:LocallyIntegrableOn u O μ)
    (Gi:LocallyIntegrableOn g O μ)
    (D:∀x∈O,fderiv ℝ u x v=g x) :
    TestedWeakDerivative μ O v u g := by
  intro p hp
  let a := fun x=>fderiv ℝ u x v
  have dp := hp.directional v
  have Ea : (fun x=>p x*a x)=fun x=>p x*g x := by
    funext x
    by_cases X:x∈O
    · rw [show a x=g x from D x X]
    · have Z : p x=0 := image_eq_zero_of_notMem_tsupport (fun h=>X (hp.2.2 h))
      rw [Z,zero_mul,zero_mul]
  have H1 : Integrable (fun x=>fderiv ℝ p x v*u x) μ := dp.integrable_mul Ui
  have H2 : Integrable (fun x=>p x*fderiv ℝ u x v) μ := by
    change Integrable (fun x=>p x*a x) μ
    rw [Ea]
    exact hp.integrable_mul Gi
  have H3 := hp.integrable_mul Ui
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable H1 H2 H3
    (fun x _=>hp.1.differentiable (by simp) x) (fun x P=>U x (hp.2.2 P))
  change (∫x,p x*a x ∂μ)=-(∫x,chartDirectional v p x*u x ∂μ) at H
  rwa [Ea] at H

omit [FiniteDimensional ℝ E] in
theorem norm_actual_classical_divergence_is_same_variational
    {ι:Type*} [Fintype ι]
    (μ:Measure E) [μ.IsAddHaarMeasure] (O:Opens E)
    (v:ι→E) (A d:ι→E→ℝ) (s:E→ℝ)
    (W:∀i,TestedWeakDerivative μ O (v i) (A i) (d i))
    (Ai:∀i,LocallyIntegrableOn (A i) O μ)
    (Di:∀i,LocallyIntegrableOn (d i) O μ)
    (S:∀x∈O,(∑ i,d i x)=s x)
    (p:E→ℝ) (hp:SmoothLocalTest O p) :
    (∫x,∑i:ι,chartDirectional (v i) p x*A i x ∂μ)= -(∫x,p x*s x ∂μ) := by
  have J (i:ι) : (∫x,chartDirectional (v i) p x*A i x ∂μ)= -(∫x,p x*d i x ∂μ) := by
    rw [W i p hp,neg_neg]
  have I (i:ι) : Integrable (fun x=>chartDirectional (v i) p x*A i x) μ :=
    (hp.directional (v i)).integrable_mul (Ai i)
  have Dp (i:ι) : Integrable (fun x=>p x*d i x) μ := hp.integrable_mul (Di i)
  rw [integral_finsetSum _ (fun i _=>I i)]
  simp_rw [J]
  rw [Finset.sum_neg_distrib,←integral_finsetSum _ (fun i _=>Dp i)]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (∑i,p x*d i x)=p x*s x
  rw [←Finset.mul_sum]
  by_cases X:x∈O
  · rw [S x X]
  · have Z : p x=0 := image_eq_zero_of_notMem_tsupport (fun h=>X (hp.2.2 h))
    simp only [Z,zero_mul]

end
end EMClassification
#print axioms EMClassification.norm_actual_classical_chart_derivative_is_same_weak
#print axioms EMClassification.norm_actual_classical_divergence_is_same_variational
