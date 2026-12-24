import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WRITTEN_LOAD_UNIQUE

/-! The linear equation is read in the same finite atlas and
the same physical density as the actual graph residual. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B]


set_option maxHeartbeats 1700000 in
theorem actualFilling_native_linear_operator_surjective_from_same_compact_solution
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (x₀ : B) (mean : (B→ᵇℝ)→L[ℝ]ℝ)
    (A : ι→SpaceModel→Matrix Ix3 Ix3 ℝ) (b : ι→Ix3→SpaceModel→ℝ) (ρ : ι→SpaceModel→ℝ)
    (ρpos : ∀ i y,y∈interior (T.core i)→0<ρ i y)
    (L : ActualFillingNormalizedHolderDomain T α x₀→L[ℝ]ActualFillingNormalizedHolderRange T α mean)
    (R : ∀ u,ActualFillingSameChartLinearLoad T A b ρ u.val.1 (L u).val.1)
    (solve : ∀ f : ActualFillingNormalizedHolderRange T α mean,
      ∃ u : ActualFillingNormalizedHolderDomain T α x₀,ActualFillingSameChartLinearLoad T A b ρ u.val.1 f.val.1) :
    Surjective L := by
  exact actualFilling_operator_surjective_of_native_equation_unique (fun u=>L u)
    (fun u f=>ActualFillingSameChartLinearLoad T A b ρ u.val.1 f.val.1) R solve
    (fun u f g h k=>actualFilling_same_Holder_range_function_injective T α mean f g
      (actualFilling_same_height_written_equation_has_unique_load T A b ρ ρpos u.val.1 f.val.1 g.val.1 h k))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_linear_operator_surjective_from_same_compact_solution
