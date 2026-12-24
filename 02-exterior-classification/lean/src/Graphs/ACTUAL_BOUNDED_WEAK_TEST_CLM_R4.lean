import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Pairing an actual bounded continuous representative with
a fixed integrable chart test is a bounded map in the true
sup norm. Genuine weak derivative and atlas overlap equations
are thus closed constraints when building graph jet spaces. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction
noncomputable section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem actualGraph_bounded_test_pair_integrable
    (μ : Measure X) (h : X→ℝ) (hf : Integrable h μ) (v : X→ᵇ ℝ) :
    Integrable (fun x=>h x*v x) μ := by
  refine (hf.abs.mul_const ‖v‖).mono'
    (hf.aestronglyMeasurable.mul v.continuous.measurable.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm x) (abs_nonneg _)

theorem actualGraph_bounded_test_pair_budget
    (μ : Measure X) (h : X→ℝ) (hf : Integrable h μ) (v : X→ᵇ ℝ) :
    |∫ x,h x*v x ∂μ|≤(∫ x,|h x| ∂μ)*‖v‖ := by
  have I := actualGraph_bounded_test_pair_integrable μ h hf v
  have H : (∫ x,|h x*v x| ∂μ)≤(∫ x,(|h x|)*‖v‖ ∂μ) := by
    apply integral_mono I.abs (hf.abs.mul_const ‖v‖)
    intro x
    change |h x*v x| ≤ (|h x|) * ‖v‖
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm x) (abs_nonneg _)
  rw [integral_mul_const] at H
  have Y := norm_integral_le_integral_norm (μ:=μ) (fun x=>h x*v x)
  rw [Real.norm_eq_abs] at Y
  exact Y.trans H

def actualGraph_bounded_test_pair_CLM
    (μ : Measure X) (h : X→ℝ) (hf : Integrable h μ) : (X→ᵇℝ)→L[ℝ]ℝ :=
  (show (X→ᵇℝ)→ₗ[ℝ]ℝ from
    { toFun:=fun v=>∫ x,h x*v x ∂μ
      map_add':=fun v w=>by
        change (∫ x,h x*(v x+w x) ∂μ)=(∫ x,h x*v x ∂μ)+(∫ x,h x*w x ∂μ)
        simp_rw [mul_add]
        exact integral_add (actualGraph_bounded_test_pair_integrable μ h hf v)
          (actualGraph_bounded_test_pair_integrable μ h hf w)
      map_smul':=fun a v=>by
        change (∫ x,h x*(a*v x) ∂μ)=a*(∫ x,h x*v x ∂μ)
        simp_rw [show ∀ x,h x*(a*v x)=a*(h x*v x) from fun _=>by ring]
        rw [integral_const_mul] }).mkContinuous (∫ x,|h x| ∂μ)
    (fun v=>by
      change ‖∫ x,h x*v x ∂μ‖≤_
      rw [Real.norm_eq_abs]
      exact actualGraph_bounded_test_pair_budget μ h hf v)

theorem actualGraph_bounded_test_pair_CLM_eval
    (μ : Measure X) (h : X→ℝ) (hf : Integrable h μ) (v : X→ᵇℝ) :
    actualGraph_bounded_test_pair_CLM μ h hf v=∫ x,h x*v x ∂μ := rfl

theorem actualGraph_chart_weak_compatibility_isClosed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (A B : ι→E→L[ℝ]ℝ) :
    IsClosed {p : E | ∀ i,A i p=B i p} := by
  have e : {p : E | ∀ i,A i p=B i p}=⋂ i,{p : E | A i p = B i p} := by
    ext p
    rw [mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter (fun i=>isClosed_eq (A i).continuous (B i).continuous)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_bounded_test_pair_integrable
#print axioms EMClassification.Tod4.actualGraph_bounded_test_pair_budget
#print axioms EMClassification.Tod4.actualGraph_bounded_test_pair_CLM_eval
#print axioms EMClassification.Tod4.actualGraph_chart_weak_compatibility_isClosed
