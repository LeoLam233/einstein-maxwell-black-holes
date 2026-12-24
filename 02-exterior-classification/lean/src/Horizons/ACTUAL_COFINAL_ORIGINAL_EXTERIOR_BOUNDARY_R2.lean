import DOC_SET_GEOMETRY_R2
import TOD6_HORIZON_ACTUAL_COFINAL_ORIGINAL_EDGE_PROJECTION

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

omit [T2Space M] in theorem ClassificationInput.actual_full_cut_edge_disjoint_exterior
    (H : ClassificationInput (M:=M) (S:=S)) :
    Disjoint (sliceEdge (range H.cut.inclusion)) H.outside := by
  apply Set.disjoint_left.mpr
  intro x hx ho
  let x' : H.outside := ⟨x,ho⟩
  have hCl : x' ∈ Subtype.val ⁻¹' closure (range H.cut.inclusion) := hx.1
  rw [← H.cutInExterior_eq_closed_pullback] at hCl
  exact hx.2 hCl

/-- The limit of the actual exterior trajectory on the original
edge projects to the boundary of the original D∞. -/
theorem ClassificationInput.original_cofinal_phase_projects_into_exterior_boundary
    (H : ClassificationInput (M:=M) (S:=S)) (c : ℝ → OriginalHorizonPhase M)
    (hEdge : ∀ s ≥ 0, (c s).raw.1 ∈ sliceEdge (range H.cut.inclusion))
    (hOutside : ∀ s ≥ 0, (c s).raw.1 ∈ closure H.outside) :
    ∀ z ∈ horizonActualOneSidedPhaseTail c, z.raw.1 ∈ closure H.outside \ H.outside := by
  let f : OriginalHorizonPhase M → M := fun z => z.raw.1
  have hC : IsClosed (f ⁻¹' closure H.outside) :=
    isClosed_closure.preimage original_horizon_phase_base_continuous
  have hSub : c '' Ici (0:ℝ) ⊆ f ⁻¹' closure H.outside := by
    rintro _ ⟨s,hs,rfl⟩
    exact hOutside s hs
  intro z hz
  exact ⟨closure_minimal hSub hC (mem_iInter.mp hz 0),
    Set.disjoint_left.mp H.actual_full_cut_edge_disjoint_exterior
      (H.original_cofinal_phase_projects_into_original_edge c hEdge z hz)⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_full_cut_edge_disjoint_exterior
#print axioms EMClassification.ClassificationInput.original_cofinal_phase_projects_into_exterior_boundary
