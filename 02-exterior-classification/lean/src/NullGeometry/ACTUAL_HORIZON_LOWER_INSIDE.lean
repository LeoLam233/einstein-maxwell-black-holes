import HORIZON_ACTUAL_PROPER_LIMIT
import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2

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

/-- A true timelike past point of a future horizon event is in
the interior DOC whenever it is still chronologically above
the outer end. Uses the actual past closure, not an open
extension of the horizon or a chosen global time. -/
theorem actual_horizon_chronological_lower_inside {p q : M}
    (hp : p ∈ H.HplusClosed)
    (hq : q ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hqp : Chronological H.g H.timeDirection q p) :
    q ∈ H.outside := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let O := {y : M | Chronological H.g H.timeDirection q y}
  have hO : IsOpen O := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz
    H.timeDirection H.direction_continuous H.timelike_direction q
  have hpP : p ∈ closure P := hp.1
  obtain ⟨y,hyO,hyP⟩ := mem_closure_iff_nhds.mp hpP O (hO.mem_nhds hqp)
  obtain ⟨r,hr,hyr⟩ := hyP
  exact ⟨⟨r,hr,hyO.trans hyr⟩,hq⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_chronological_lower_inside
