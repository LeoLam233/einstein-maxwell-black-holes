import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_STRICT_DERIVATIVE_GLUE_R5
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_BANACH_R2
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The same mean-zero physical range is a closed isometric
subspace of its finite genuine Hölder chart values. Therefore
the compatible local derivatives lie in that same range, by a
limit of actual physical residual difference quotients. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric ContinuousLinearMap
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
variable {B ι E : Type*} [TopologicalSpace B] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualFilling_native_Holder_chart_embedding_closed_range
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ) :
    IsClosed (Set.range (actualFillingNativeHolderRangeChartSlots A α m)) := by
  let J := actualFillingNativeHolderRangeChartSlots A α m
  have I : Isometry J := Isometry.of_dist_eq (fun u v=>by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    exact (actualFilling_native_Holder_range_norm_eq_true_finite_chart_norm A α m (u-v)).symm)
  exact I.isClosedEmbedding.isClosed_range

set_option maxHeartbeats 2050000 in
theorem actualFilling_native_mu_zero_chart_derivatives_glue_automatically
    (A : ActualFillingHolderAtlas B ι) (α : ℝ) (m : (B→ᵇℝ)→L[ℝ]ℝ)
    (F : E→ActualFillingNormalizedHolderRange A α m) (w : E)
    (D : ∀ i,E→L[ℝ]actualGraphHolderSubmodule (A.core i) α)
    (H : ∀ i,HasStrictFDerivAt (fun z=>(F z).val.2 i) (D i) w) :
    ∃ L : E→L[ℝ]ActualFillingNormalizedHolderRange A α m,
      HasStrictFDerivAt F L w ∧
      ∀ i,((ContinuousLinearMap.proj i).comp
        ((actualFillingNativeHolderRangeChartSlots A α m).comp L))=D i := by
  let J := actualFillingNativeHolderRangeChartSlots A α m
  let P := ContinuousLinearMap.pi D
  have C : IsClosed (Set.range J) := actualFilling_native_Holder_chart_embedding_closed_range A α m
  have R (v : E) : ∃ y : ActualFillingNormalizedHolderRange A α m,J y=P v := by
    let f := fun t : ℝ=>t⁻¹ • (J (F (w+t • v))-J (F w))
    have X : HasDerivAt (fun t : ℝ=>w+t • v) v 0 := by
      change HasDerivAt ((fun _ : ℝ=>w)+(fun t : ℝ=>id t • v)) v 0
      simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) w).add
        ((hasDerivAt_id (0:ℝ)).smul_const v)
    have T : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 (P v)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have Z : w+(0:ℝ) • v=w := by simp only [zero_smul,add_zero]
      have k : HasFDerivAt (fun z=>(F z).val.2 i) (D i) (w+(0:ℝ) • v) :=
        Z.symm ▸ (H i).hasFDerivAt
      have Y := (k.comp_hasDerivAt 0 X).tendsto_slope_zero
      change Tendsto (fun t : ℝ=>(f t) i) (𝓝[≠] (0:ℝ)) (𝓝 (D i v))
      change Tendsto (fun t : ℝ=>t⁻¹ • ((F (w+t • v)).val.2 i-(F w).val.2 i))
        (𝓝[≠] (0:ℝ)) (𝓝 (D i v))
      simpa only [Function.comp_apply,zero_add,zero_smul,add_zero] using Y
    have Q : ∀ᶠ t in 𝓝[≠] (0:ℝ),f t∈Set.range J :=
      Eventually.of_forall (fun t=>⟨t⁻¹ • (F (w+t • v)-F w),by simp only [f,map_smul,map_sub]⟩)
    exact C.mem_of_tendsto T Q
  obtain ⟨L,LL⟩ := actualFilling_compatible_native_chart_linear_rows_lift_to_actual_meanZero_range A α m P R
  change J.comp L=P at LL
  have U (i : ι) : (ContinuousLinearMap.proj i).comp (J.comp L)=D i := by
    rw [LL]
    exact ContinuousLinearMap.ext (fun _=>rfl)
  refine ⟨L,actualFilling_strict_derivative_from_same_finite_chart_rows A α m F w L (fun i=>?_),
    fun i=>U i⟩
  change HasStrictFDerivAt (fun z=>(F z).val.2 i) ((ContinuousLinearMap.proj i).comp (J.comp L)) w
  rw [U]
  exact H i

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_Holder_chart_embedding_closed_range
#print axioms EMClassification.Tod4.actualFilling_native_mu_zero_chart_derivatives_glue_automatically
