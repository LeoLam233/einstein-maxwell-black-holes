import TOD6_ACTUAL_EXP_UNIFORM_RADIUS
import TOD6_ACTUAL_HORIZON_BOOST_LIMIT_EXCLUSION
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2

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

/-- One genuine original chart IVP about the future-facing
horizon point, with the entire parameter target inside I⁺ of the
selected end. No starting point is required to be inside D∞. -/
theorem actual_horizon_exp_above_selected_end (p : M)
    (hp : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    let e := extChartAt STModel p
    ∃ O : Set SpaceTimeModel, O ⊆ e.target ∧
      (∀ y ∈ O, e.symm y ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) ∧
      Nonempty (ActualChartIVP (coordTensor H.g p) O (e p)) := by
  let e := extChartAt STModel p
  let z := e p
  let Q := chronoFuture H.g H.timeDirection H.saturatedEnd
  let O := e.target ∩ e.symm ⁻¹' Q
  have hpS : p ∈ e.source := mem_extChartAt_source p
  have hzT : z ∈ e.target := e.map_source hpS
  have hQ : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    rintro q ⟨x,hx,hxq⟩
    have ho := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction x
    exact mem_of_superset (ho.mem_nhds hxq) (fun _ hh => ⟨x,hx,hh⟩)
  have hO : IsOpen O := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) hQ
  have hzO : z ∈ O := ⟨hzT,by change e.symm (e p) ∈ Q; rwa [e.left_inv hpS]⟩
  exact ⟨O,inter_subset_left,fun _ h => h.2,
    actualChartIVP_exists H.g H.g_smooth H.lorentz p O hO inter_subset_left z hzO⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_exp_above_selected_end

