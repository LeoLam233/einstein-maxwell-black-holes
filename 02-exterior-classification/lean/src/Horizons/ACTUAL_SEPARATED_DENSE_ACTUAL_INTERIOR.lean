import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EXACT_PROJECTION_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem original_actual_separated_interior_dense_from_persistent_labeled_windows
    (E : Set X)
    (h : ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels E),
      ∃ U V W : Set X, IsOpen U ∧ V ⊆ E ∧
        l ∈ OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels E) U V ∧
        ∀ p ∈ U, ∃ B : OriginalLocalExteriorBranchPair E p, B.pos = V ∧ B.neg = W) :
    Dense {l : OriginalExteriorSideGerm (originalExteriorSideLabels E) | l.point ∈ E} := by
  intro l
  obtain ⟨U,V,W,hU,hVE,hl,hB⟩ := h l
  obtain ⟨L,hL⟩ := original_actual_persistent_branch_label_lifts_closed_window_reads_point E U V W hB
  let q := L.symm ⟨l,hl⟩
  have hq : (q:X) ∈ closure V ∩ U := q.2
  have hD : ∀ A ∈ 𝓝 (q:X), ∃ x ∈ A, x ∈ V := mem_closure_iff_nhds.mp hq.1
  apply mem_closure_iff_nhds.mpr
  intro A hA
  let f := fun x : ↥(closure V ∩ U) => (L x).val
  have hC : Continuous f := continuous_subtype_val.comp L.continuous
  have hqA : f q = l := congrArg Subtype.val (L.apply_symm_apply ⟨l,hl⟩)
  have hN : f ⁻¹' A ∈ 𝓝 q := hC.continuousAt.tendsto (by rwa [hqA])
  rw [nhds_subtype_eq_comap] at hN
  rcases mem_comap.mp hN with ⟨C,hCq,hCS⟩
  obtain ⟨x,hx,hxV⟩ := hD (C∩U) (inter_mem hCq (hU.mem_nhds hq.2))
  let x' : ↥(closure V ∩ U) := ⟨x,subset_closure hxV,hx.2⟩
  refine ⟨f x',hCS hx.1,?_⟩
  change (L x').val.point ∈ E
  have hRead := hL (L x')
  rw [L.symm_apply_apply] at hRead
  rw [←hRead]
  exact hVE hxV

end
end EMClassification
#print axioms EMClassification.original_actual_separated_interior_dense_from_persistent_labeled_windows