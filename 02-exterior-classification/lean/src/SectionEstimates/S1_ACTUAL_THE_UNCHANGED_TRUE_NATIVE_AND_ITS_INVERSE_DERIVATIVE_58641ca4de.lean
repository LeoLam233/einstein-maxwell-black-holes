import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_COMPACT_NATIVE_METRIC_FAMILY_ORIENTS_ITS_UNIT_CONE_WITH_THE_LITERAL_VERTICAL_R2
import TOD4_S1_ACTUAL_SMOOTH_OBSERVER_ORIGINAL_FUTURE_NATIVE_ROOM
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace

namespace EMClassification.Tod4
open Set Filter Function Topology Metric ContinuousLinearMap
open scoped Manifold Topology ContDiff
noncomputable section

abbrev ActualS1NativeProductModel := ℝ×SpaceModel
abbrev ActualS1NativeProductMetric := ActualS1NativeProductModel→L[ℝ]ActualS1NativeProductModel→L[ℝ]ℝ

def actualS1NativeProductMetric (G : Cov2) (F : ActualS1NativeProductModel→SpaceTimeModel)
    (q : ActualS1NativeProductModel) : ActualS1NativeProductMetric :=
  let J := fderiv ℝ F q
  ((ContinuousLinearMap.compL ℝ ActualS1NativeProductModel SpaceTimeModel ℝ).flip J).comp
    ((chartB G (F q)).comp J)

theorem actualS1_native_product_metric_is_the_original_form_in_the_true_two_written_vectors
    (G : Cov2) (F : ActualS1NativeProductModel→SpaceTimeModel) (q u v : ActualS1NativeProductModel) :
    actualS1NativeProductMetric G F q u v=chartB G (F q) (fderiv ℝ F q u) (fderiv ℝ F q v) :=
  rfl

theorem actualS1_a_true_local_smooth_inverse_gives_injection_for_the_entire_metric_chart_derivative
    (F : OpenPartialHomeomorph ActualS1NativeProductModel SpaceTimeModel)
    (q : ActualS1NativeProductModel) (Q : q∈F.source)
    (FC : ContDiffAt ℝ ∞ F q) (IC : ContDiffAt ℝ ∞ F.symm (F q)) :
    Injective (fderiv ℝ F q) := by
  have D := (IC.differentiableAt (by simp)).hasFDerivAt.comp q
    (FC.differentiableAt (by simp)).hasFDerivAt
  have E : (F.symm∘F)=ᶠ[𝓝 q] id := by
    filter_upwards [F.open_source.eventually_mem Q] with x X
    exact F.left_inv X
  have eq := D.fderiv
  rw [E.fderiv_eq,(hasFDerivAt_id q).fderiv] at eq
  intro a b H
  have j (w : ActualS1NativeProductModel) :
      fderiv ℝ F.symm (F q) (fderiv ℝ F q w)=w := by
    change ((fderiv ℝ F.symm (F q)).comp (fderiv ℝ F q)) w=w
    rw [←eq]
    rfl
  exact (j a).symm.trans ((congrArg (fderiv ℝ F.symm (F q)) H).trans (j b))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_product_metric_is_the_original_form_in_the_true_two_written_vectors
#print axioms EMClassification.Tod4.actualS1_a_true_local_smooth_inverse_gives_injection_for_the_entire_metric_chart_derivative
