import TOD6_ACTUAL_RAY_REGION_STATIONARY
import TOD6_ACTUAL_HORIZON_LOWER_INSIDE

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The entire original open future horizon lies in the ray
working region: the closed tube lives in the true DOC and the
horizon frontier misses the open chronological past. -/
theorem actual_open_future_horizon_in_rayRegion (R : ℝ) {p : M}
    (hp : p ∈ H.HplusClosed)
    (hI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    p ∈ H.rayRegion R := by
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  have hP : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro q ⟨r,hr,hqr⟩
    have ho := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction r
    exact mem_of_superset (ho.mem_nhds hqr) (fun _ h => ⟨r,hr,h⟩)
  refine ⟨hI,?_⟩
  rintro ⟨q,_,hq⟩
  have hqP : q.val ∈ P := q.property.1
  have hpP : p ∈ P := hq ▸ hqP
  exact hp.2 (hP.interior_eq.symm ▸ hpP)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_open_future_horizon_in_rayRegion

