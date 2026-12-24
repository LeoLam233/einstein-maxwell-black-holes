import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_RANGE_LOADS_EXACT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_LINEAR_LOAD_SURJECTIVE_R3

/-! The true fixed physical mean-zero Hölder range supplies all
the data required by the already constructed compact inverse.
This adapter is deliberately independent of the Schauder chart
selection, so it keeps the original normed spaces opaque. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace ContinuousLinearMap Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology BoundedContinuousFunction BigOperators
noncomputable section
variable {B ι X : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [Fintype ι]

theorem actualFilling_native_range_solution_from_all_mean_zero_Holder_data
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (μ : Measure B) [IsFiniteMeasure μ]
    (Q : X→(B→ᵇℝ)→Prop)
    (solve : ∀ (f : B→ᵇℝ) P,0<P→(∫ x,f x ∂μ)=0→
      (∀ i,ActualGraphLocalScalarHolderBound (A.core i) α P (f∘(A.chart i).symm))→
      ∃ u,Q u f) (f : ActualFillingNormalizedHolderRange A α (actualFillingHolderSamePhysicalMean μ)) :
    ∃ u,Q u f.val.1 := by
  let m := actualFillingHolderSamePhysicalMean μ
  obtain ⟨P,P₀,F⟩ := actualFilling_same_Holder_range_sup_and_chart_bounds_from_native_slots A α m f
  exact solve f.val.1 P P₀ (actualFilling_holder_range_reads_true_physical_mean A α μ f) F

theorem actualFilling_linear_surjectivity_from_true_continuous_compatible_load
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (x₀ : B) (μ : Measure B) [IsFiniteMeasure μ]
    (A : ι→SpaceModel→Matrix Ix3 Ix3 ℝ) (b : ι→Ix3→SpaceModel→ℝ) (ρ : ι→SpaceModel→ℝ)
    (ρpos : ∀ i y,y∈interior (T.core i)→0<ρ i y)
    (L : ActualFillingNormalizedHolderDomain T α x₀→L[ℝ]
      ActualFillingNormalizedHolderRange T α (actualFillingHolderSamePhysicalMean μ))
    (R : ∀ u,ActualFillingSameChartLinearLoad T A b ρ u.val.1 (L u).val.1)
    (solve : ∀ (f : B→ᵇℝ) P,0<P→(∫ x,f x ∂μ)=0→
      (∀ i,ActualGraphLocalScalarHolderBound (T.core i) α P (f∘(T.chart i).symm))→
      ∃ u : ActualFillingNormalizedHolderDomain T α x₀,
        ActualFillingSameChartLinearLoad T A b ρ u.val.1 f) : Surjective L :=
  actualFilling_native_linear_operator_surjective_from_same_compact_solution
    T α x₀ (actualFillingHolderSamePhysicalMean μ) A b ρ ρpos L R
    (actualFilling_native_range_solution_from_all_mean_zero_Holder_data T α μ
      (fun (u : ActualFillingNormalizedHolderDomain T α x₀) f=>ActualFillingSameChartLinearLoad T A b ρ u.val.1 f)
      solve)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_range_solution_from_all_mean_zero_Holder_data
#print axioms EMClassification.Tod4.actualFilling_linear_surjectivity_from_true_continuous_compatible_load
