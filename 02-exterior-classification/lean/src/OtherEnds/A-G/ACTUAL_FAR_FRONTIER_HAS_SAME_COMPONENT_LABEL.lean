import TOD6_OTHER_END_ACTUAL_FRONTIER_LIFTS_INTO_SAME_LABEL_CLOSURE
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- The frontier in the actual marked Cartesian tail has an actual
separated boundary label reached from the same original component.
At this point no arbitrary choice between distinct boundary labels
is made: the chosen label belongs to the closure of the interior
preimage of the component. -/
theorem ClassificationInput.other_end_actual_far_frontier_has_a_same_component_label
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (p₀ : H.outside) (q : SpaceModel) (hq : E.R₀ < ‖q‖)
    (hFront : q ∈ frontier {x : SpaceModel | E.R₀ < ‖x‖ ∧
      ∃ p ∈ H.cutComponent p₀, p.val = E.ι x}) :
    ∃ l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),
      l.point = E.ι q ∧ l ∈ closure {l | ∃ p ∈ H.cutComponent p₀, l.point = p.val} := by
  let _ := H.hausdorff
  let Ω := {x : SpaceModel | E.R₀ < ‖x‖ ∧ ∃ p ∈ H.cutComponent p₀, p.val = E.ι x}
  let r := (E.R₀ + ‖q‖)/2
  let R := ‖q‖+1
  have hr : E.R₀ < r := by dsimp [r]; linarith
  have hq' : r < ‖q‖ := by dsimp [r]; linarith
  let U : Set SpaceModel := {x | r < ‖x‖ ∧ ‖x‖ < R}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hqU : q ∈ U := ⟨hq',lt_add_of_pos_right _ zero_lt_one⟩
  have hqC : q ∈ closure (U ∩ Ω) := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨x,hx,hxo⟩ := mem_closure_iff_nhds.mp hFront.1 (V ∩ U)
      (Filter.inter_mem hV (hU.mem_nhds hqU))
    exact ⟨x,hx.1,hx.2,hxo⟩
  have hAt : ContinuousAt E.ι q :=
    E.smooth.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hq)
  let K := {l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) |
    l.point ∈ E.ι '' {x : SpaceModel | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}}
  let L := {l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) |
    ∃ p ∈ H.cutComponent p₀, l.point = p.val}
  let π := OriginalExteriorSideGerm.point (sheets:=originalExteriorSideLabels H.outside)
  have hK : IsCompact K := H.other_end_actual_original_labels_over_closed_annulus_compact E r R hr
  have hRead : E.ι '' (U ∩ Ω) ⊆ π '' (K ∩ L) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,hpx⟩ := hx.2.2
    have hxC : E.ι x ∈ closure H.outside := subset_closure (hpx ▸ p.property)
    have hSur := original_actual_separated_projection_hits_every_closure_point H.outside
      (fun p hp => Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure hp))
    obtain ⟨l,hl⟩ := hSur ⟨E.ι x,hxC⟩
    have hl' : l.point = E.ι x := congrArg Subtype.val hl
    exact ⟨l,⟨⟨x,⟨hx.1.1.le,hx.1.2.le⟩,hl'.symm⟩,⟨p,hp,hl'.trans hpx.symm⟩⟩,hl'⟩
  have hLim : E.ι q ∈ closure (E.ι '' (U ∩ Ω)) :=
    by
      apply mem_closure_iff_nhds.mpr
      intro W hW
      obtain ⟨x,hxW,hxU⟩ := mem_closure_iff_nhds.mp hqC (E.ι ⁻¹' W) (hAt.tendsto hW)
      exact ⟨E.ι x,hxW,⟨x,hxU,rfl⟩⟩
  obtain ⟨l,hl,hqL⟩ :=
    other_end_actual_original_frontier_lifts_into_same_label_closure π
      OriginalExteriorSideGerm.point_continuous K L hK _ hRead _ hLim
  exact ⟨l,hqL,hl.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_far_frontier_has_a_same_component_label

