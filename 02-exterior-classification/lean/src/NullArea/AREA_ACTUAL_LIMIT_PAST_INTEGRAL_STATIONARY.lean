import NULL_AREA_ACTUAL_LIMIT_PAST_MEASURE_PRESERVING_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Exact stationary change of variables for signed integration over
the true limiting past with the actual Lorentzian volume. -/
theorem ClassificationInput.actualLimitingPast_setIntegral_stationary
    (H : ClassificationInput (M:=M) (S:=S)) (t : ℝ) (w : M → ℝ) :
    let P := chronoPast H.g H.timeDirection H.saturatedEnd
    (∫ x in P, w (H.flow.eval t x) ∂H.actualLorentzVolume) =
      ∫ x in P, w x ∂H.actualLorentzVolume := by
  let e := (H.actualStationaryHomeomorph t).toMeasurableEquiv
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  have he : MeasurePreserving e (H.actualLorentzVolume.restrict P) (H.actualLorentzVolume.restrict P) :=
    H.actualLimitingPast_measurePreserving t
  exact he.integral_comp' w

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualLimitingPast_setIntegral_stationary
