import TOD6_OTHER_END_ACTUAL_SEPARATED_BOUNDARY_COMPACT_FROM_TRUNCATED_R6
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Every true separated old-cut boundary label projects to the ambient
closure of that same old cut, and to the actual D∞ frontier. This is
pointwise, so it needs no global truncation or compactness assumption. -/
theorem ClassificationInput.other_end_actual_original_Lambda_label_projects_to_old_cut_closure_and_DOC_frontier
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside) (hx₀ : x₀∈H.cutInExterior) :
    ∀ l∈closure (H.otherEndActualSeparatedOriginalCut x₀) \ H.otherEndActualSeparatedOriginalCut x₀,
      l.point∈closure (range H.cut.inclusion) ∧ l.point∈frontier H.outside ∧ l.point∉H.outside := by
  let X := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  let L := H.otherEndActualSeparatedOriginalCut x₀
  let π : X → M := OriginalExteriorSideGerm.point
  have hπ : Continuous π := OriginalExteriorSideGerm.point_continuous
  have hProj : L⊆π ⁻¹' (closure (range H.cut.inclusion) ∩ closure H.outside) := by
    rintro l ⟨p,hp,hE⟩
    have hP : p∈H.cutInExterior := connectedComponentIn_subset _ _ hp
    change l.point∈closure (range H.cut.inclusion) ∩ closure H.outside
    rw [hE]
    exact ⟨subset_closure hP,subset_closure p.property⟩
  have hCl := closure_minimal hProj ((isClosed_closure.inter isClosed_closure).preimage hπ)
  have hRel := H.cutComponent_closed x₀ hx₀
  obtain ⟨C,hC,hEq⟩ := isClosed_induced_iff.mp hRel
  have hSub : L⊆π ⁻¹' C := by
    rintro l ⟨p,hp,hE⟩
    have hP : p∈(Subtype.val : H.outside→M) ⁻¹' C := by rwa [hEq]
    change l.point∈C
    rw [hE]
    exact hP
  have hCC := closure_minimal hSub (hC.preimage hπ)
  intro l hl
  have hO : π l∉H.outside := by
    intro hIn
    let p : H.outside := ⟨π l,hIn⟩
    have hP : p∈(Subtype.val : H.outside→M) ⁻¹' C := hCC hl.1
    exact hl.2 ⟨p,hEq ▸ hP,rfl⟩
  refine ⟨(hCl hl.1).1,?_,hO⟩
  rw [frontier,H.actualOutside_isOpen.interior_eq]
  exact ⟨(hCl hl.1).2,hO⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_Lambda_label_projects_to_old_cut_closure_and_DOC_frontier
