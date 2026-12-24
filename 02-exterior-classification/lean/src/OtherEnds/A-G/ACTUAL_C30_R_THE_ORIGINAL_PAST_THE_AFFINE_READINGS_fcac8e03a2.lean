import TOD6_ACTUAL_HORIZON_CLOSED_STATIONARY_GERM
open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_chronoFuture_saturatedEnd_stationary_preimage (t : ℝ) :
    H.flow.eval t ⁻¹' chronoFuture H.g H.timeDirection H.saturatedEnd =
      chronoFuture H.g H.timeDirection H.saturatedEnd := by
  ext p
  change (∃ a ∈ H.saturatedEnd, Chronological H.g H.timeDirection a (H.flow.eval t p)) ↔
    (∃ a ∈ H.saturatedEnd, Chronological H.g H.timeDirection a p)
  constructor
  · rintro ⟨a,ha,h⟩
    have h' := H.stationary_chronological (-t) h
    rw [← H.flow.add,neg_add_cancel,H.flow.zero] at h'
    exact ⟨_,saturation_stable H.flow _ ha (-t),h'⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,saturation_stable H.flow _ ha t,H.stationary_chronological t h⟩

theorem actual_Hminus_closed_stationary_preimage (t : ℝ) :
    H.flow.eval t ⁻¹' H.HminusClosed = H.HminusClosed := by
  let e := H.actualStationaryHomeomorph t
  change e ⁻¹' frontier (chronoFuture H.g H.timeDirection H.saturatedEnd) = _
  rw [e.preimage_frontier]
  exact congrArg frontier (H.actual_chronoFuture_saturatedEnd_stationary_preimage t)

theorem actual_Hminus_closed_stationary (t : ℝ) {p : M} (hp : p ∈ H.HminusClosed) :
    H.flow.eval t p ∈ H.HminusClosed := by
  change p ∈ H.flow.eval t ⁻¹' H.HminusClosed
  rwa [H.actual_Hminus_closed_stationary_preimage t]

end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_chronoFuture_saturatedEnd_stationary_preimage
#print axioms EMClassification.ClassificationInput.actual_Hminus_closed_stationary_preimage
#print axioms EMClassification.ClassificationInput.actual_Hminus_closed_stationary