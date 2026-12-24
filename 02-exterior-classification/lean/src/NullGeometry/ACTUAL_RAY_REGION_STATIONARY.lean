import NULL_AREA_RAY_REGION_OPEN
import NULL_AREA_ACTUAL_PAST_STATIONARY_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The test region is preserved by the original complete
stationary flow; the original closed outer tube remains excluded. -/
theorem actual_rayRegion_stationary (R t : ℝ) :
    MapsTo (H.flow.eval t) (H.rayRegion R) (H.rayRegion R) := by
  intro x hx
  change x ∈ chronoFuture H.g H.timeDirection H.saturatedEnd ∧
    x ∉ Subtype.val '' H.closedTube R at hx
  change H.flow.eval t x ∈ chronoFuture H.g H.timeDirection H.saturatedEnd ∧
    H.flow.eval t x ∉ Subtype.val '' H.closedTube R
  refine ⟨?_,?_⟩
  · rcases hx.1 with ⟨q,hq,hqx⟩
    refine ⟨H.flow.eval t q,?_,H.stationary_chronological t hqx⟩
    obtain ⟨s,z,hz,rfl⟩ := hq
    rw [← H.flow.add]
    exact ⟨t+s,z,hz,rfl⟩
  · intro hC
    have h := H.closedTube_ambient_stationary R (-t) hC
    rw [← H.flow.add,neg_add_cancel,H.flow.zero] at h
    exact hx.2 h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_rayRegion_stationary
