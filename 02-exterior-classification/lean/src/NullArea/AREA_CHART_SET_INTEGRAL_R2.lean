import NULL_AREA_WRITTEN_CHART_MEASURE_R3
import NULL_AREA_REGULAR_IMAGE_BOREL_R3
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

theorem nullArea_written_chart_setIntegral (e : OpenPartialHomeomorph X E) (p : X)
    (μ : Measure E) (ρ : E → ℝ) {A : Set X} (hA : MeasurableSet A) (hsub : A ⊆ e.source)
    (w : X → ℝ) (hw : Measurable w)
    (hm : AEMeasurable ρ (μ.restrict (e '' A))) (hρ : ∀ z ∈ e '' A, 0 ≤ ρ z) :
    (∫ x in A, w x ∂nullAreaWrittenChartMeasure e p μ ρ) =
      ∫ z in e '' A, ρ z * w (e.symm z) ∂μ := by
  let F := nullAreaChartExtension e p
  have hF := nullAreaChartExtension_measurable e p
  have hI := nullArea_regular_image_borel e hA hsub
  have hpre : e.target ∩ F ⁻¹' A = e '' A := by
    ext y
    constructor
    · rintro ⟨hy,hyA⟩
      have hEq : F y = e.symm y := by classical simp [F,nullAreaChartExtension,hy]
      exact ⟨e.symm y, hEq ▸ hyA, e.right_inv hy⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨e.map_source (hsub hx),?_⟩
      have hEq : F (e x) = x := by
        classical simp [F,nullAreaChartExtension,e.map_source (hsub hx),e.left_inv (hsub hx)]
      change F (e x) ∈ A
      rwa [hEq]
  unfold nullAreaWrittenChartMeasure
  rw [Measure.restrict_map hF hA,Measure.restrict_restrict (hA.preimage hF)]
  rw [inter_comm,hpre]
  rw [integral_map hF.aemeasurable hw.aestronglyMeasurable]
  rw [restrict_withDensity hI]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hI] with y hy
  have hyT : y ∈ e.target := by
    obtain ⟨x,hx,rfl⟩ := hy
    exact e.map_source (hsub hx)
  classical
  simp [nullAreaChartExtension,hyT,ENNReal.toReal_ofReal (hρ y hy),smul_eq_mul]

end
end EMClassification
#print axioms EMClassification.nullArea_written_chart_setIntegral
