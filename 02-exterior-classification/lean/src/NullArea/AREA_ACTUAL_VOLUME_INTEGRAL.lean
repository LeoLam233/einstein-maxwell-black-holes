import NULL_AREA_ACTUAL_LORENTZ_MEASURE_R3
import NULL_AREA_ACTUAL_VOLUME_CONT_R3
import NULL_AREA_CHART_SET_INTEGRAL_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Intrinsic unsigned spacetime integration reads as the original
coordinate volume factor on any actual chart domain. -/
theorem actualLorentzVolume_chart_integral (μ : Measure M)
    (hμ : ∀ p : M, μ.restrict (extChartAt STModel p).source =
        (H.actualLorentzChartVolume p).restrict (extChartAt STModel p).source)
    (p : M) {A : Set M} (hA : MeasurableSet A) (hsub : A ⊆ (extChartAt STModel p).source)
    (w : M → ℝ) (hw : Measurable w) :
    (∫ x in A, w x ∂μ) =
      ∫ z in (extChartAt STModel p) '' A,
        chartVolumeDensity (coordTensor H.g p) z * w ((extChartAt STModel p).symm z) := by
  let e : OpenPartialHomeomorph M SpaceTimeModel := nullAreaRealExtOpenChart p
  let ρ := chartVolumeDensity (coordTensor H.g p)
  have hRes : μ.restrict A = (H.actualLorentzChartVolume p).restrict A := by
    have hr := congrArg (fun ν : Measure M => ν.restrict A) (hμ p)
    rwa [Measure.restrict_restrict hA,Measure.restrict_restrict hA,
      inter_eq_self_of_subset_left hsub] at hr
  have hI : MeasurableSet (e '' A) := nullArea_regular_image_borel e hA hsub
  have hs : e '' A ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hsub hx)
  have hc : ContinuousOn ρ (e '' A) := (actualLorentzChartDensity_continuousOn H.g H.g_smooth p).mono hs
  have hm : AEMeasurable ρ (volume.restrict (e '' A)) := hc.aemeasurable hI
  change (∫ x, w x ∂μ.restrict A) = _
  rw [hRes]
  exact nullArea_written_chart_setIntegral e p volume ρ hA hsub w hw hm
    (fun _ _ => Real.sqrt_nonneg _)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualLorentzVolume_chart_integral
