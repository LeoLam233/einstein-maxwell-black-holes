import TOD6_OTHER_END_ACTUAL_EPIGRAPH_ANCHOR_FROM_SAME_LABEL_CLOSURE
import TOD6_HORIZON_ACTUAL_SEPARATED_INTERIOR_CANONICAL_GERM_R3
open Filter Set Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Transfer the strict sign on the same original component in the cut
to its labelled closure. Only a continuous coordinate reader on that
closure is needed; one does not assume the cut is open in the ambient
spacetime. -/
theorem other_end_actual_closed_cut_label_reads_weak_cut_signs
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E W V : Set X) (C : Set (OriginalExteriorSideGerm (originalExteriorSideLabels E)))
    (hCE : ∀ k ∈ C, k.point ∈ E) (hV : V ⊆ E)
    (hWo : IsOpen W) (hVo : IsOpen V)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels E))
    (hl : l ∈ closure C) (hL : l ∈ OriginalExteriorSideGerm.sideWindow W V)
    (hOut : l.point ∉ E)
    (j : Y → X) (G : OriginalExteriorSideGerm (originalExteriorSideLabels E) → Y)
    (hG : ContinuousWithinAt G (closure C) l)
    (hAgree : ∀ᶠ k in 𝓝[C] l, j (G k) = k.point)
    (hAt : j (G l) = l.point) (f g : Y → ℝ)
    (hf : ContinuousAt f (G l)) (hg : ContinuousAt g (G l))
    (hSign : ∀ᶠ y in 𝓝 (G l), j y ∈ V ↔ (0 < f y ∧ 0 < g y)) :
    0 ≤ f (G l) ∧ 0 ≤ g (G l) ∧ (f (G l) = 0 ∨ g (G l) = 0) := by
  have _ : NeBot (𝓝[C] l) := mem_closure_iff_nhdsWithin_neBot.mp hl
  have hc : Tendsto G (𝓝[C] l) (𝓝 (G l)) := hG.mono subset_closure
  have hW : ∀ᶠ k in 𝓝[C] l, k ∈ OriginalExteriorSideGerm.sideWindow W V :=
    nhdsWithin_le_nhds ((OriginalExteriorSideGerm.isOpen_side_window W V hWo hVo).mem_nhds hL)
  have hPositive : ∀ᶠ k in 𝓝[C] l, 0 < f (G k) ∧ 0 < g (G k) := by
    filter_upwards [hW,self_mem_nhdsWithin,hAgree,hc.eventually hSign] with k hk hkC hEq hS
    have hkV : V ∈ k.germ := hk.2
    rw [original_exterior_interior_all_label_filters_are_actual_nhds E k (hCE k hkC)] at hkV
    rw [hEq] at hS
    exact hS.mp (mem_of_mem_nhds hkV)
  have hF := isClosed_Ici.mem_of_tendsto (hf.tendsto.comp hc) (hPositive.mono fun _ hs => hs.1.le)
  have hG' := isClosed_Ici.mem_of_tendsto (hg.tendsto.comp hc) (hPositive.mono fun _ hs => hs.2.le)
  refine ⟨hF,hG',?_⟩
  by_contra! h
  have hM := hSign.self_of_nhds.mpr ⟨lt_of_le_of_ne hF h.1.symm,lt_of_le_of_ne hG' h.2.symm⟩
  rw [hAt] at hM
  exact hOut (hV hM)

end
end EMClassification
#print axioms EMClassification.other_end_actual_closed_cut_label_reads_weak_cut_signs
