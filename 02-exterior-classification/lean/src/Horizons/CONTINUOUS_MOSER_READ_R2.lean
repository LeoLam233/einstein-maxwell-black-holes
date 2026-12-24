import TOD6_HORIZON_LOG_MOSER_REMOVE_TAU_R2

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- A continuous scalar acquires the pointwise lower bound from the
a.e. lower bound on a measure which gives all neighborhoods positive
mass. This is the actual contact readback after Moser iteration. -/
theorem horizon_continuous_lower_bound_of_ae
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) {x : X} {a : ℝ} (hf : ContinuousAt f x)
    (hμ : ∀ U : Set X, U ∈ 𝓝 x → μ U ≠ 0)
    (ha : ∀ᵐ y ∂μ, a ≤ f y) :
    a ≤ f x := by
  by_contra hn
  have hLt : f x < a := lt_of_not_ge hn
  have hU : {y | f y < a} ∈ 𝓝 x :=
    hf.tendsto (isOpen_Iio.mem_nhds hLt)
  apply hμ _ hU
  apply measure_mono_null (t := {y | ¬ a ≤ f y})
  · exact fun y hy h => (not_lt_of_ge h) hy
  · exact ae_iff.mp ha

end
end EMClassification
#print axioms EMClassification.horizon_continuous_lower_bound_of_ae

