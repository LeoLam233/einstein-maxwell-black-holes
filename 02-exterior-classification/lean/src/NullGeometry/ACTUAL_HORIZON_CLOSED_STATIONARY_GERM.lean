import DOC_ACTUAL_FLOWBOX_SATURATED_EMBEDDING_R2
import DOC_ORIGINAL_STATIONARY_CHRONOLOGY

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_chronoPast_saturatedEnd_stationary_preimage (t : ℝ) :
    H.flow.eval t ⁻¹' chronoPast H.g H.timeDirection H.saturatedEnd =
      chronoPast H.g H.timeDirection H.saturatedEnd := by
  ext p
  change (∃ a ∈ H.saturatedEnd, Chronological H.g H.timeDirection (H.flow.eval t p) a) ↔
    (∃ a ∈ H.saturatedEnd, Chronological H.g H.timeDirection p a)
  constructor
  · rintro ⟨a,ha,h⟩
    have h' := H.stationary_chronological (-t) h
    rw [← H.flow.add,neg_add_cancel,H.flow.zero] at h'
    exact ⟨_,saturation_stable H.flow _ ha (-t),h'⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,saturation_stable H.flow _ ha t,H.stationary_chronological t h⟩

theorem actual_Hplus_closed_stationary_preimage (t : ℝ) :
    H.flow.eval t ⁻¹' H.HplusClosed = H.HplusClosed := by
  let e := H.actualStationaryHomeomorph t
  change e ⁻¹' frontier (chronoPast H.g H.timeDirection H.saturatedEnd) = _
  rw [e.preimage_frontier]
  exact congrArg frontier (H.actual_chronoPast_saturatedEnd_stationary_preimage t)

theorem actual_Hplus_closed_stationary (t : ℝ) {p : M} (hp : p ∈ H.HplusClosed) :
    H.flow.eval t p ∈ H.HplusClosed := by
  change p ∈ H.flow.eval t ⁻¹' H.HplusClosed
  rwa [H.actual_Hplus_closed_stationary_preimage t]

end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_chronoPast_saturatedEnd_stationary_preimage
#print axioms EMClassification.ClassificationInput.actual_Hplus_closed_stationary_preimage
#print axioms EMClassification.ClassificationInput.actual_Hplus_closed_stationary