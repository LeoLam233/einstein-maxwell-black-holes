import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- The finite spacetime partition can be removed from the pulled
ray integrand without losing absolute integrability. The partition
is one on the support of the actual unmodified cost. -/
theorem nullArea_rayPartition_integrable_sum {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (w : ι → X → ℝ) (v : X → ℝ)
    (hPart : ∀ x ∈ support v, ∑ i ∈ s, w i x = 1)
    (hi : ∀ i ∈ s, Integrable (fun x => w i x * v x) μ) :
    Integrable v μ ∧ (∫ x, v x ∂μ) = ∑ i ∈ s, (∫ x, w i x * v x ∂μ) := by
  let f := fun (i : ι) x => w i x * v x
  have he : (fun x => ∑ i ∈ s, f i x) = v := by
    funext x
    change (∑ i ∈ s, w i x * v x) = v x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ support v
    · rw [hPart x hx,one_mul]
    · rw [notMem_support.mp hx,mul_zero]
  refine ⟨?_,?_⟩
  · rw [← he]
    exact integrable_finsetSum s (fun i hi' => hi i hi')
  · calc
      _ = ∫ x, (∑ i ∈ s, f i x) ∂μ := congrArg (fun g : X → ℝ => ∫ x, g x ∂μ) he.symm
      _ = _ := integral_finsetSum s (fun i hi' => hi i hi')

end
end EMClassification
#print axioms EMClassification.nullArea_rayPartition_integrable_sum
