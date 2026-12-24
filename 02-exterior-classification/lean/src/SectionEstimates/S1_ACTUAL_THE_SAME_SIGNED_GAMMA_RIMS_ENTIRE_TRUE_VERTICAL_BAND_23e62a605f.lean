import TOD4_TOD5_S1_ACTUAL_GAMMA_PAYS_ONE_CLOSED_HEIGHT_BAND_WITH_ITS_TRUE_OLD_SIDES_AND_NATIVE_CLOCK_R3

import TOD4_TOD5_S1_ACTUAL_EVERY_CLOSED_ARTIFICIAL_RIM_CONTACT_READS_ITS_OWN_ENDPOINT_INCLUDING_THE_NATURAL_EDGE_R3

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 13500000 in
/-- On the genuine artificial rim, use the actual old-side label
and the actual side gap, not a sign of the projected limit point.
A signed displacement of the same old height then preserves the
old sign at *every* physical DOC point of its true vertical band.
On the fixed annulus the old/new equality remains a whole germ. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_same_genuine_signed_gamma_rims_preserve_both_clocks_on_the_entire_visible_band
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let G := B.catalogue.data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let τ := B.catalogue.data.τ
    let Y : Set (Quotient T) := G.W∩closure D
    let old := fun y : Y=>τ (G.Γ y).val
    ∀ (L Rim : Set (Quotient T)),IsCompact L→L⊆G.W→
      ∃ ρ>0,∀ (new : Y→ℝ),
        (∀ y : Y,y.val∈L→y.val∈Rim→
          (∃ l : G.labels,G.i l=G.Γ y∧l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.past∧old y<new y) ∨
          (∃ l : G.labels,G.i l=G.Γ y∧l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.future∧new y<old y) ∨
          new=ᶠ[𝓝 y]old) →
        ∀ (y : Y) (z : G.U),y.val∈L→y.val∈Rim→p z=y.val→z.val∈E→
          |τ z.val-old y|≤ρ →
          (τ z.val<old y∧τ z.val<new y)∨
          (old y<τ z.val∧new y<τ z.val)∨new=ᶠ[𝓝 y]old := by
  classical
  intro G T p E D τ Y old L Rim LC LW
  obtain ⟨ρ,ρ₀,rooms⟩ :=
    B.actual_the_same_compact_gamma_band_reads_its_original_DOC_signs_and_each_true_native_inverse L LC LW
  refine ⟨ρ,ρ₀,?_⟩
  intro new classify y z yL yR same see time
  obtain ⟨e,W,N,R,_,yN,NW,WS,oldread,_,all⟩ := rooms y yL
  have yW : y.val∈W.O := NW yN
  have oldY : old y=W.h y.val := oldread y yN
  have cell : y.val∈closure D∩W.O := ⟨y.property.2,yW⟩
  have wt := (W.motion y.val yW (W.h y.val) (R.heightInClock y.val cell)).2.1
  have exactLabel : G.Γ y=W.γ y.val := by
    have h : τ (W.γ y.val).val=W.h y.val := by rw [(W.contact y.val cell).1]; exact wt
    exact actualS1_true_short_class_and_clock_separate_the_labelled_source
      G.U G.φ G.r G.T τ B.catalogue.data.τ_read
      (Prod.ext ((G.Γp y).trans (W.contact y.val cell).2.symm) (oldY.trans h.symm))
  obtain ⟨_,_,_,_,_,_,vis,_⟩ := all z same time
  have inside : τ z.val∈Ioo (R.lo (e y.val)) (R.hi (e y.val)) := (vis.mp see).2
  rcases classify y yL yR with up|down|unchanged
  · obtain ⟨l,gl,band,θ⟩ := up
    have root := (B.actual_the_full_closed_rim_uses_its_own_native_height_as_the_correct_endpoint_even_at_the_natural_edge
      y e W R yW (WS yW) exactLabel l gl).1 band
    have pos : τ z.val<old y := by
      rw [oldY,root,(R.ends y.val).2]
      exact inside.2
    exact Or.inl ⟨pos,pos.trans θ⟩
  · obtain ⟨l,gl,band,θ⟩ := down
    have root := (B.actual_the_full_closed_rim_uses_its_own_native_height_as_the_correct_endpoint_even_at_the_natural_edge
      y e W R yW (WS yW) exactLabel l gl).2 band
    have pos : old y<τ z.val := by
      rw [oldY,root,(R.ends y.val).1]
      exact inside.1
    exact Or.inr (Or.inl ⟨pos,θ.trans pos⟩)
  · exact Or.inr (Or.inr unchanged)

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_same_genuine_signed_gamma_rims_preserve_both_clocks_on_the_entire_visible_band
