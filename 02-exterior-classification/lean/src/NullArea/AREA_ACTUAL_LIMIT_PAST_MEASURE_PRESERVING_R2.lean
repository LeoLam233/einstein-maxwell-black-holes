import NULL_AREA_ACTUAL_VOLUME_STATIONARY_GLOBAL
import NULL_AREA_ACTUAL_PAST_STATIONARY_R2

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

/-- Restricting the original spacetime measure to the limiting past
does not break the actual stationary measure preservation. -/
theorem actualLimitingPast_measurePreserving (t : ℝ) :
    let P := chronoPast H.g H.timeDirection H.saturatedEnd
    MeasurePreserving (H.flow.eval t) (H.actualLorentzVolume.restrict P) (H.actualLorentzVolume.restrict P) := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let e := H.actualStationaryHomeomorph t
  have ho : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,hy,hxy⟩
    have hh := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction y
    exact mem_of_superset (hh.mem_nhds hxy) (fun z hz => ⟨y,hy,hz⟩)
  have hP : MeasurableSet P := ho.measurableSet
  have hInv : e ⁻¹' P = P :=
    Set.ext fun p => H.actualLimitingPast_stationary_mem_iff t p
  have h := H.actualLorentzVolume_stationary t
  refine ⟨h.measurable,?_⟩
  ext A hA
  rw [Measure.map_apply h.measurable hA,
    Measure.restrict_apply (hA.preimage h.measurable),Measure.restrict_apply hA]
  have hh := congrArg (fun μ : Measure M => μ (A ∩ P)) h.map_eq
  rw [Measure.map_apply h.measurable (hA.inter hP),preimage_inter] at hh
  change H.actualLorentzVolume (e ⁻¹' A ∩ e ⁻¹' P) = _ at hh
  rw [hInv] at hh
  exact hh

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualLimitingPast_measurePreserving
