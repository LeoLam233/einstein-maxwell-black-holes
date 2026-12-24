import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_RANGE_NORM_GLUING_R4
import TOD4_GRAPH_ACTUAL_HOLDER_COMPOSE_STRICT_R13

/-! Genuine chartwise strict derivatives glue with no loss
at overlaps: the actual finite chart norm already controls
the entire registered physical mean-zero scalar. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric ContinuousLinearMap Asymptotics
open scoped Topology BoundedContinuousFunction ContDiff BigOperators
noncomputable section
variable {B ι E : Type*} [TopologicalSpace B] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 1650000 in
theorem actualFilling_strict_derivative_from_same_finite_chart_rows
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ)
    (F : E→ActualFillingNormalizedHolderRange A α m)
    (w : E) (L : E→L[ℝ]ActualFillingNormalizedHolderRange A α m)
    (H : ∀ i,HasStrictFDerivAt (fun z=>(F z).val.2 i)
      ((ContinuousLinearMap.proj i).comp
        ((actualFillingNativeHolderRangeChartSlots A α m).comp L)) w) :
    HasStrictFDerivAt F L w := by
  let J := actualFillingNativeHolderRangeChartSlots A α m
  apply HasStrictFDerivAt.of_isLittleO
  apply isLittleO_iff.mpr
  intro c c₀
  have R (i : ι) := isLittleO_iff.mp (H i).isLittleO c₀
  have RR : ∀ᶠ z : E×E in 𝓝 (w,w), ∀ i,
      ‖(F z.1).val.2 i-(F z.2).val.2 i-
        (L (z.1-z.2)).val.2 i‖≤c*‖z.1-z.2‖ :=
    Filter.eventually_all.mpr R
  filter_upwards [RR] with z Z
  change ‖F z.1-F z.2-L (z.1-z.2)‖≤c*‖z.1-z.2‖
  rw [actualFilling_native_Holder_range_norm_eq_true_finite_chart_norm A α m]
  change ‖J (F z.1-F z.2-L (z.1-z.2))‖≤_
  rw [map_sub,map_sub]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg c₀.le (norm_nonneg _))).2
  intro i
  exact Z i

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_strict_derivative_from_same_finite_chart_rows
