import TOD6_OTHER_END_ACTUAL_EVERY_ACTUAL_SITE_DISJOINT_FROM_A_SELECTED_END_TAIL_HAS_A_UNIFORM_RADIAL_BOUND_FROM_RAW_H
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_LAMBDA_LABEL_PROJECTS_TO_THE_TRUE_OLD_CUT_CLOSURE_AND_THE_REAL_DOC_FRONTIER_R2

open Set Filter Function Topology
open scoped Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- At every sufficiently far original truncation, the corresponding
compact K contains the entire genuinely selected Λ. Off the closed
physical radial tail, the truncation preserves the very same labelled
closure, including the neighborhoods of all genuine Λ labels. -/
theorem ClassificationInput.actualS1_true_far_truncations_retain_the_same_labelled_old_cut_closure_off_the_closed_tail
    (H : ClassificationInput (M:=M) (S:=S)) (hCore : H.OriginalMarkedCofinalCore)
    (a : H.cutInExterior) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let A := H.otherEndActualSeparatedOriginalCut a.val
    ∃ r₀ > H.R, ∀ r ≥ r₀,
      let K : Set L := closure {l : L | l ∈ A ∧ l.point ∉ endTail H.selectedEnd.ι r}
      let U : Set L := (OriginalExteriorSideGerm.point ⁻¹' (H.selectedEnd.ι '' {u : SpaceModel | r ≤ ‖u‖}))ᶜ
      IsCompact K ∧ K ⊆ closure A ∧ IsOpen U ∧ closure A \ A ⊆ U ∧ closure A ∩ U = K ∩ U := by
  classical
  intro L A
  obtain ⟨r₀,hr₀,hClosed⟩ := H.other_end_actual_selected_closed_tail_is_closed_in_ambient
  obtain ⟨hTr,_⟩ :=
    H.other_end_actual_disjoint_site_radius_bounds_with_the_genuine_core_make_the_true_generator_boundary_compact
      hCore a.val a.property (fun j r _ dis =>
        H.other_end_actual_disjoint_original_site_has_radial_bound_from_the_physical_fields a.val a.property j r dis)
  refine ⟨r₀,hr₀,?_⟩
  intro r hr K U
  have hK : IsCompact K := hTr r (hr₀.trans_le hr)
  have Ksub : K ⊆ closure A := closure_mono (fun _ p => p.1)
  let π : L → M := OriginalExteriorSideGerm.point
  have Uo : IsOpen U := ((hClosed r hr).preimage (show Continuous π from
    OriginalExteriorSideGerm.point_continuous)).isOpen_compl
  have AU : closure A \ A ⊆ U := by
    intro l hl hlTail
    have hn : l.point ∉ H.outside := by
      exact (H.other_end_actual_original_Lambda_label_projects_to_old_cut_closure_and_DOC_frontier
        a.val a.property l hl).2.2
    obtain ⟨u,hu,he⟩ := (show π l ∈ H.selectedEnd.ι '' {u : SpaceModel | r ≤ ‖u‖} from hlTail)
    apply hn
    change π l∈H.outside
    rw [← he]
    exact H.saturation_inside ⟨0,H.selectedEnd.ι u,⟨u,hr₀.trans_le (hr.trans hu),rfl⟩,H.flow.zero _⟩
  refine ⟨hK,Ksub,Uo,AU,Subset.antisymm ?_ (fun _ h => ⟨Ksub h.1,h.2⟩)⟩
  intro l hl
  refine ⟨?_,hl.2⟩
  change l ∈ closure {l : L | l ∈ A ∧ l.point ∉ endTail H.selectedEnd.ι r}
  apply mem_closure_iff_nhds.mpr
  intro B hB
  obtain ⟨b,hb,hA⟩ := mem_closure_iff_nhds.mp hl.1 (B ∩ U)
    (inter_mem hB (Uo.mem_nhds hl.2))
  refine ⟨b,hb.1,hA,?_⟩
  rintro ⟨u,hu,he⟩
  exact hb.2 ⟨u,(show r < ‖u‖ from hu).le,he⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_far_truncations_retain_the_same_labelled_old_cut_closure_off_the_closed_tail
