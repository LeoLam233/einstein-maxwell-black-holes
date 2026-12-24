import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SMOOTH_CORE_R14

/-! Every native smooth core element comes from the same smooth
mean-zero height and its actual measured coordinate gradient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [CompactSpace B] [Fintype ι]

theorem actualFilling_native_core_reads_same_height
    (μ : Measure B) [IsFiniteMeasure μ]
    (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e i).symm (e i).target)
    (β : ι→B→ℝ) (βC : ∀ i,Continuous (β i)) (βS : ∀ i,tsupport (β i)⊆(e i).source)
    (w : StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp (ActualFillingGradientSlots ι) 2 μ))
    (hw : w∈actualFillingNativeSmoothVariationalCore μ e he β βC βS) :
    ∃ u : B→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ u ∧ (∫ x,u x ∂μ)=0 ∧
      ((stationaryGraphScalarRead w : Lp ℝ 2 μ) : B→ℝ)=ᵐ[μ] u ∧
      ((stationaryGraphGradientRead w : Lp (ActualFillingGradientSlots ι) 2 μ) : B→ActualFillingGradientSlots ι)=ᵐ[μ]
        actualFillingWeightedGradient e β u := by
  obtain ⟨u,rfl⟩ := hw
  refine ⟨u.val,u.property.1,u.property.2,?_,?_⟩
  · exact (actualFilling_compact_continuous_memLp μ u.val u.property.1.continuous).coeFn_toLp
  · exact (actualFilling_compact_continuous_memLp μ _ (actualFilling_same_weightedGradient_continuous
      e he β βC βS u.val u.property.1)).coeFn_toLp

theorem actualFilling_native_core_scalar_has_actual_zero_mean
    (μ : Measure B) [IsFiniteMeasure μ]
    (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ i,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e i).symm (e i).target)
    (β : ι→B→ℝ) (βC : ∀ i,Continuous (β i)) (βS : ∀ i,tsupport (β i)⊆(e i).source)
    (w : StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp (ActualFillingGradientSlots ι) 2 μ))
    (hw : w∈actualFillingNativeSmoothVariationalCore μ e he β βC βS) :
    (∫ x,stationaryGraphScalarRead w x ∂μ)=0 := by
  obtain ⟨_,_,M,E,_⟩ := actualFilling_native_core_reads_same_height μ e he β βC βS w hw
  exact (integral_congr_ae E).trans M

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_core_reads_same_height
#print axioms EMClassification.Tod4.actualFilling_native_core_scalar_has_actual_zero_mean