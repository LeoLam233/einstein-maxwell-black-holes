import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SMOOTH_CORE_R14
import TOD4_GRAPH_ACTUAL_PHYSICAL_ATLAS_NULL_TRANSFER_R3
import TOD4_GRAPH_ACTUAL_FILLING_MOLLIFIER_CHART_SUPPORT_R3

/-! A compact true chart test is put in the native normalized
core by subtracting exactly its physical volume mean. This does
not change any actual derivative. A same-density mean-zero
load therefore pairs identically with the original test. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

def actualFillingSubtractPhysicalMean (μ : Measure B) (v : B→ℝ) : B→ℝ :=
  fun x=>v x-(∫ y,v y ∂μ)/μ.real univ

theorem actualFilling_smooth_normalized_test_in_true_core
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (v : B→ℝ) (V : ContMDiff CutModel 𝓘(ℝ) ∞ v) :
    actualFillingSubtractPhysicalMean A.volume v∈actualFillingSmoothMeanZeroCore A.volume := by
  let μ := A.volume
  let m := (∫ y,v y ∂μ)/μ.real univ
  have p : 0<μ.real univ := ENNReal.toReal_pos
    (actualGraph_physical_atlas_open_positive A univ isOpen_univ univ_nonempty).ne'
    (measure_ne_top _ _)
  refine ⟨V.sub contMDiff_const,?_⟩
  have I : Integrable v μ := V.continuous.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  change (∫ x,v x-m ∂μ)=0
  rw [integral_sub I (integrable_const m),integral_const,smul_eq_mul]
  change (∫ x,v x ∂μ)-μ.real univ*((∫ x,v x ∂μ)/μ.real univ)=0
  field_simp [p.ne']
  ring

omit [T2Space B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] [CompactSpace B] in
theorem actualFilling_mean_subtraction_keeps_actual_chart_gradient
    (μ : Measure B) (e : ι→OpenPartialHomeomorph B SpaceModel)
    (he : ∀ k,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (e k).symm (e k).target)
    (β : ι→B→ℝ) (v : B→ℝ) (V : ContMDiff CutModel 𝓘(ℝ) ∞ v) :
    actualFillingWeightedGradient e β (actualFillingSubtractPhysicalMean μ v)=
      actualFillingWeightedGradient e β v := by
  let m := (∫ y,v y ∂μ)/μ.real univ
  funext x
  apply PiLp.ext
  rintro ⟨k,i⟩
  change β k x*actualFillingChartGradient (e k) (actualFillingSubtractPhysicalMean μ v) x i =
    β k x*actualFillingChartGradient (e k) v x i
  unfold actualFillingChartGradient
  by_cases h : x∈(e k).source
  · rw [ite_eq_left h,ite_eq_left h]
    congr 1
    have d := ((actualFilling_written_scalar_smooth_on_same_chart (e k) (he k) v V).contDiffAt
      ((e k).open_target.mem_nhds ((e k).map_source h))).differentiableAt (by simp)
    unfold chartDirectional
    change (fderiv ℝ ((v ∘ (e k).symm) - fun _=>m) (e k x)) (endUnitAxis i)=_
    rw [fderiv_sub d (differentiableAt_const m),(hasFDerivAt_const (𝕜:=ℝ) m (e k x)).fderiv,
       sub_zero]
  · rw [ite_eq_right h,ite_eq_right h]

omit [TopologicalSpace B] [ChartedSpace SpaceModel B] [T2Space B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
    [CompactSpace B] [Fintype ι] in
theorem actualFilling_zero_mean_load_same_pairing_after_test_normalization
    (μ : Measure B) (f v : B→ℝ) (f0 : (∫ x,f x ∂μ)=0)
    (fI : Integrable f μ) (fv : Integrable (fun x=>f x*v x) μ) :
    (∫ x,f x*actualFillingSubtractPhysicalMean μ v x ∂μ)=∫ x,f x*v x ∂μ := by
  let m := (∫ x,v x ∂μ)/μ.real univ
  simp_rw [actualFillingSubtractPhysicalMean,mul_sub]
  rw [integral_sub fv (fI.mul_const m),integral_mul_const,f0,zero_mul,sub_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_smooth_normalized_test_in_true_core
#print axioms EMClassification.Tod4.actualFilling_mean_subtraction_keeps_actual_chart_gradient
#print axioms EMClassification.Tod4.actualFilling_zero_mean_load_same_pairing_after_test_normalization