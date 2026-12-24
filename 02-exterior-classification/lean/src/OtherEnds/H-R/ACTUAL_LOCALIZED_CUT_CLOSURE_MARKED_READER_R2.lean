import TOD6_OTHER_END_ACTUAL_MARKED_ROOM_EXACT_ON_ORIGINAL_CUT
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- Near a particular original marked point, the labelled closure of
the distinguished cut component is the closure of points of that
component in a single bounded marked room. Its own coordinate reader
is therefore continuous up to that local boundary. -/
theorem other_end_actual_localized_cut_closure_has_same_open_marked_reader
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (x : SpaceModel) (r : ℝ) (hr : 0 < r)
    (hR : E.R₀ < ‖x‖-r) :
    let C := {l : X | ∃ p ∈ H.cutComponent x₀, p.val = l.point}
    ∃ W : Set M, IsOpen W ∧ E.ι x ∈ W ∧
      ∃ G : X → SpaceModel,
        ContinuousOn G (closure (C ∩ OriginalExteriorSideGerm.point ⁻¹' W)) ∧
        (∀ l ∈ closure (C ∩ OriginalExteriorSideGerm.point ⁻¹' W),
          E.R₀ < ‖G l‖ ∧ E.ι (G l) = l.point) ∧
        (∀ l ∈ closure C, l.point ∈ W →
          l ∈ closure (C ∩ OriginalExteriorSideGerm.point ⁻¹' W)) := by
  intro C
  let _ : T2Space M := H.hausdorff
  have hTail : closedBall x r ⊆ {v : SpaceModel | E.R₀ < ‖v‖} := by
    intro v hv
    have hV : ‖v-x‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hv
    have hT : ‖x‖ ≤ ‖v‖ + ‖x-v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x-v) v |>.trans_eq (add_comm _ _)
    rw [norm_sub_rev] at hT
    change E.R₀ < ‖v‖
    linarith
  obtain ⟨W,hW,hRoom⟩ := H.other_end_actual_marked_room_is_exact_on_original_cut
    E (ball x r) isOpen_ball (ball_subset_closedBall.trans hTail)
  have hxW : E.ι x ∈ W := by
    have hxI : E.ι x ∈ range H.cut.inclusion ∩ W := by
      rw [hRoom]
      exact ⟨x,mem_ball_self hr,rfl⟩
    exact hxI.2
  let _ : CompactSpace (closedBall x r) := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
  let J := fun v : closedBall x r => E.ι v.val
  have hCI : Continuous J := E.embedded.continuous.comp
    (continuous_subtype_val.subtype_mk (fun v => hTail v.property))
  have hImage : range J = E.ι '' closedBall x r := by
    ext y
    exact ⟨fun ⟨v,hv⟩ => ⟨v,v.property,hv⟩, fun ⟨v,hv,hy⟩ => ⟨⟨v,hv⟩,hy⟩⟩
  have hClosed : IsClosed (E.ι '' closedBall x r) := by
    rw [←hImage]
    exact (isCompact_range hCI).isClosed
  have hSub : closure (C ∩ OriginalExteriorSideGerm.point ⁻¹' W) ⊆
      OriginalExteriorSideGerm.point ⁻¹' (E.ι '' closedBall x r) := by
    apply closure_minimal _ (hClosed.preimage OriginalExteriorSideGerm.point_continuous)
    rintro l ⟨⟨p,hp,hpl⟩,hl⟩
    have hSite : l.point ∈ range H.cut.inclusion := hpl ▸
      (connectedComponentIn_subset H.cutInExterior x₀ hp)
    have hMembership := show l.point ∈ range H.cut.inclusion ∩ W from ⟨hSite,hl⟩
    rw [hRoom] at hMembership
    exact image_mono ball_subset_closedBall hMembership
  obtain ⟨G,hGC,hG⟩ := H.other_end_actual_labels_have_continuous_same_marked_coordinates
    E (closure (C ∩ OriginalExteriorSideGerm.point ⁻¹' W)) (by
      intro l hl
      obtain ⟨v,hv,he⟩ := hSub hl
      exact ⟨v,hTail hv,he.symm⟩)
  refine ⟨W,hW,hxW,G,hGC,fun l hl => ⟨(hG l hl).1,(hG l hl).2.symm⟩,?_⟩
  intro l hl hWl
  have hV : IsOpen (OriginalExteriorSideGerm.point ⁻¹' W : Set X) :=
    hW.preimage OriginalExteriorSideGerm.point_continuous
  apply (mem_closure_iff_nhds).mpr
  intro N hN
  obtain ⟨k,hkN,hkC⟩ := mem_closure_iff_nhds.mp hl
    (N ∩ OriginalExteriorSideGerm.point ⁻¹' W) (Filter.inter_mem hN (hV.mem_nhds hWl))
  exact ⟨k,hkN.1,hkC,hkN.2⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_localized_cut_closure_has_same_open_marked_reader

