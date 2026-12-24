import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CORE_READ_R7
import TOD4_GRAPH_ACTUAL_FILLING_MEAN_ZERO_PHYSICAL_TEST_R2

/-! A compact physical test enters the very same native completion
by its actual smooth mean-zero pair, not by abstract density or
an independent extension of the chart gradient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

def actualFillingNativeInsertSmoothTest
    (μ : Measure B) [IsFiniteMeasure μ] (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ k,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e k).symm (e k).target)
    (β : ι→B→ℝ) (βC : ∀ k,Continuous (β k)) (βS : ∀ k,tsupport (β k)⊆(e k).source)
    (v : actualFillingSmoothMeanZeroCore μ) :
    StationaryGraphCompleted (actualFillingNativeSmoothVariationalCore μ e he β βC βS) :=
  ⟨actualFillingSmoothPairLinear μ e he β βC βS v,subset_closure ⟨v,rfl⟩⟩

omit [T2Space B] [Nonempty B] [SecondCountableTopology B] in
theorem actualFilling_native_insert_smooth_test_same_original_reads
    (μ : Measure B) [IsFiniteMeasure μ] (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ k,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e k).symm (e k).target)
    (β : ι→B→ℝ) (βC : ∀ k,Continuous (β k)) (βS : ∀ k,tsupport (β k)⊆(e k).source)
    (v : actualFillingSmoothMeanZeroCore μ) :
    let D := actualFillingNativeSmoothVariationalCore μ e he β βC βS
    let V := actualFillingNativeInsertSmoothTest μ e he β βC βS v
    (stationaryGraphCompleteScalar D V : B→ℝ)=ᵐ[μ] v.val ∧
      (stationaryGraphCompleteGradient D V : B→ActualFillingGradientSlots ι)=ᵐ[μ]
        actualFillingWeightedGradient e β v.val := by
  intro D V
  refine ⟨(actualFilling_compact_continuous_memLp μ v.val v.property.1.continuous).coeFn_toLp,
    (actualFilling_compact_continuous_memLp μ _ (actualFilling_same_weightedGradient_continuous
      e he β βC βS v.val v.property.1)).coeFn_toLp⟩

theorem actualFilling_native_compact_test_is_member_of_actual_smooth_mean_zero_core
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (q : B)
    (hq : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart q) (A.chart q).source)
    (O : Opens SpaceModel) (Ot : (O:Set SpaceModel)⊆(A.chart q).target)
    (φ : SpaceModel→ℝ) (T : SmoothLocalTest O φ) :
    actualFillingSubtractPhysicalMean A.volume (actualFillingZeroLift (A.chart q) φ)∈
      actualFillingSmoothMeanZeroCore A.volume :=
  actualFilling_smooth_normalized_test_in_true_core A _ ((actualFilling_chart_smooth_zero_lift
    (A.chart q) hq φ T.1 T.2.1 (T.2.2.trans Ot)).1)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_insert_smooth_test_same_original_reads
#print axioms EMClassification.Tod4.actualFilling_native_compact_test_is_member_of_actual_smooth_mean_zero_core
