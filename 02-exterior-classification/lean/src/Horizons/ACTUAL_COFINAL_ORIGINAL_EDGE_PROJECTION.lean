import TOD6_HORIZON_ACTUAL_FULL_CUT_PHYSICAL_EDGE_CLOSED_R2
import TOD6_HORIZON_ACTUAL_ONE_SIDED_PHASE_TAIL_COMPACT
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_TOPOLOGY_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- All cofinal phases of the same original physical trajectory
still project to the original finite edge. Compact phase limits
cannot introduce points on the artificial truncating face. -/
theorem ClassificationInput.original_cofinal_phase_projects_into_original_edge
    (H : ClassificationInput (M:=M) (S:=S)) (c : ℝ → OriginalHorizonPhase M)
    (h : ∀ s ≥ 0, (c s).raw.1 ∈ sliceEdge (range H.cut.inclusion)) :
    ∀ z ∈ horizonActualOneSidedPhaseTail c, z.raw.1 ∈ sliceEdge (range H.cut.inclusion) := by
  let f : OriginalHorizonPhase M → M := fun z => z.raw.1
  have hC : IsClosed (f ⁻¹' sliceEdge (range H.cut.inclusion)) :=
    H.actual_full_cut_original_edge_closed.preimage original_horizon_phase_base_continuous
  have hSub : c '' Ici (0:ℝ) ⊆ f ⁻¹' sliceEdge (range H.cut.inclusion) := by
    rintro _ ⟨s,hs,rfl⟩
    exact h s hs
  intro z hz
  exact closure_minimal hSub hC (mem_iInter.mp hz 0)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cofinal_phase_projects_into_original_edge
