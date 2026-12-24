import NULL_AREA_WRITTEN_CHART_MEASURE_R3
import NULL_AREA_REGULAR_IMAGE_BOREL_R3
import NULL_AREA_DENSITY_TRANSPORT_R2

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Two genuine coordinate chart measures agree on their actual
overlap when the same transition derivative transports the density. -/
theorem nullArea_written_overlap_measure
    (e f : OpenPartialHomeomorph X E) (p q : X) (μ : Measure E) [μ.IsAddHaarMeasure]
    (w v : E → ℝ) (T : E → E) (D : E → E →L[ℝ] E)
    (hT : ∀ x ∈ e.source ∩ f.source, T (e x) = f x)
    (hD : ∀ x ∈ e.source ∩ f.source, HasFDerivAt T (D (e x)) (e x))
    (hJac : ∀ x ∈ e.source ∩ f.source, w (e x) = |(D (e x)).det| * v (f x)) :
    (nullAreaWrittenChartMeasure e p μ w).restrict (e.source ∩ f.source) =
      (nullAreaWrittenChartMeasure f q μ v).restrict (e.source ∩ f.source) := by
  ext S hS
  let A := S ∩ (e.source ∩ f.source)
  have hA : MeasurableSet A := hS.inter (e.open_source.measurableSet.inter f.open_source.measurableSet)
  have hAe : A ⊆ e.source := fun _ hx => hx.2.1
  have hAf : A ⊆ f.source := fun _ hx => hx.2.2
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS]
  change nullAreaWrittenChartMeasure e p μ w A = nullAreaWrittenChartMeasure f q μ v A
  rw [nullAreaWrittenChartMeasure_apply e p μ w hA,nullAreaWrittenChartMeasure_apply f q μ v hA,
    inter_eq_self_of_subset_left hAe,inter_eq_self_of_subset_left hAf]
  have him : T '' (e '' A) = f '' A := by
    rw [image_image]
    exact image_congr (fun x hx => hT x hx.2)
  have hin : InjOn T (e '' A) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [hT x hx.2,hT y hy.2] at he
    exact congrArg e (f.injOn (hAf hx) (hAf hy) he)
  rw [← him]
  refine nullArea_density_transport μ (f':=D) (nullArea_regular_image_borel e hA hAe)
    (him.symm ▸ nullArea_regular_image_borel f hA hAf) ?_ hin w v ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (hD x hx.2).hasFDerivWithinAt
  · rintro _ ⟨x,hx,rfl⟩
    rw [hT x hx.2]
    exact hJac x hx.2

end
end EMClassification
#print axioms EMClassification.nullArea_written_overlap_measure
