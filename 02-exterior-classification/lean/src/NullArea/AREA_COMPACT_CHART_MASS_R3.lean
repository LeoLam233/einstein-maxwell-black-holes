import NULL_AREA_WRITTEN_CHART_MEASURE_R3
import NULL_AREA_REGULAR_IMAGE_BOREL_R3

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace EMClassification

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]

/-- Continuous densities on the true coordinate image of a compact
chart subset have finite mass. The original sphere area can therefore
be bounded using finitely many relatively compact chart neighborhoods. -/
theorem nullArea_written_chart_compact_lt_top (e : OpenPartialHomeomorph X E) (p : X)
    (μ : Measure E) [IsLocallyFiniteMeasure μ] (ρ : E → ℝ)
    {K : Set X} (hK : IsCompact K) (hsub : K ⊆ e.source)
    (hρ : ContinuousOn ρ e.target) :
    nullAreaWrittenChartMeasure e p μ ρ K < ∞ := by
  have hKe : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hsub)
  have heK : e '' K ⊆ e.target := by
    rintro y ⟨x,hx,he⟩
    rw [← he]
    exact e.map_source (hsub hx)
  have hρK : ContinuousOn ρ (e '' K) := hρ.mono heK
  obtain ⟨C,hC⟩ := (hKe.image_of_continuousOn hρK).bddAbove
  rw [nullAreaWrittenChartMeasure_apply e p μ ρ hK.isClosed.measurableSet,
    inter_eq_self_of_subset_left hsub,withDensity_apply _ hKe.isClosed.measurableSet]
  have hle : (∫⁻ y in e '' K, ENNReal.ofReal (ρ y) ∂μ) ≤
      ∫⁻ y in e '' K, ENNReal.ofReal C ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hKe.isClosed.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal (hC ⟨y,hy,rfl⟩)
  rw [lintegral_const,Measure.restrict_apply_univ] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKe.measure_lt_top)

end EMClassification
#print axioms EMClassification.nullArea_written_chart_compact_lt_top
