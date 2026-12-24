import TOD6_OTHER_END_ACTUAL_TRUNCATED_SEPARATED_CUT_COMPACT_FROM_FINITE_CORE
import TOD6_OTHER_END_ACTUAL_SELECTED_CLOSED_TAIL_AMBIENT_R3
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Boundary of the true distinguished cut in the original separated
completion. All labels over the same interior cut component are used;
on the interior the original physical label is already unique. -/
def ClassificationInput.otherEndActualSeparatedOriginalCut
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside) :
    Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :=
  {l | ∃ p ∈ H.cutComponent x₀, l.point = p.val}

/-- Relative closedness on the original D∞ gives genuine closedness
of Λ in the separated completion, and the ambient closed selected
tail cannot approach Λ. Therefore a compact truncated old cut
supplies the compact generator boundary used by the next section. -/
theorem ClassificationInput.other_end_actual_separated_boundary_compact_from_truncated_cut
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside)
    (hx₀ : x₀ ∈ H.cutInExterior) (r : ℝ) (hr : H.R < r)
    (hClosed : IsClosed (H.selectedEnd.ι '' {x : SpaceModel | r ≤ ‖x‖}))
    (hC : IsCompact (closure {l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside) |
      (∃ p ∈ H.cutComponent x₀, l.point = p.val) ∧ l.point ∉ endTail H.selectedEnd.ι r})) :
    IsCompact (closure (H.otherEndActualSeparatedOriginalCut x₀) \
      H.otherEndActualSeparatedOriginalCut x₀) := by
  let X := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  let L := H.otherEndActualSeparatedOriginalCut x₀
  let π : X → M := OriginalExteriorSideGerm.point
  have hπ : Continuous π := OriginalExteriorSideGerm.point_continuous
  have hRel := H.cutComponent_closed x₀ hx₀
  obtain ⟨C,hC',hEq⟩ := isClosed_induced_iff.mp hRel
  have hSub : L ⊆ π ⁻¹' C := by
    intro l hl
    obtain ⟨p,hp,he⟩ := hl
    have hp' : p ∈ (Subtype.val : H.outside → M) ⁻¹' C := by rwa [hEq]
    change l.point ∈ C
    rw [he]
    exact hp'
  have hMem : closure L ⊆ π ⁻¹' C := closure_minimal hSub (hC'.preimage hπ)
  have hIn (l : X) (hl : l ∈ closure L) (hO : π l ∈ H.outside) : l ∈ L := by
    let p : H.outside := ⟨π l,hO⟩
    have hp : p ∈ (Subtype.val : H.outside → M) ⁻¹' C := hMem hl
    rw [hEq] at hp
    exact ⟨p,hp,rfl⟩
  have hOut (l : X) (hl : l ∈ L) : π l ∈ H.outside := by
    obtain ⟨p,_,he⟩ := hl
    change l.point ∈ H.outside
    rw [he]
    exact p.property
  have hΛ : closure L \ L = closure L ∩ (π ⁻¹' H.outside)ᶜ := by
    ext l
    exact ⟨fun h => ⟨h.1,fun ho => h.2 (hIn l h.1 ho)⟩,
      fun h => ⟨h.1,fun hl => h.2 (hOut l hl)⟩⟩
  have hΛcl : IsClosed (closure L \ L) := by
    rw [hΛ]
    exact isClosed_closure.inter (H.actualOutside_isOpen.preimage hπ).isClosed_compl
  let A := H.selectedEnd.ι '' {x : SpaceModel | r ≤ ‖x‖}
  have hAOut : A ⊆ H.outside := by
    rintro _ ⟨x,hx,rfl⟩
    exact H.saturation_inside ⟨0,H.selectedEnd.ι x,⟨x,hr.trans_le hx,rfl⟩,H.flow.zero _⟩
  apply hC.of_isClosed_subset hΛcl
  intro l hl
  have hNo : π l ∉ A := fun h => ((show l ∈ (π ⁻¹' H.outside)ᶜ from
    (hΛ ▸ hl).2) (hAOut h))
  have hNear : (π ⁻¹' A)ᶜ ∈ 𝓝 l := (hClosed.preimage hπ).isOpen_compl.mem_nhds hNo
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨v,hv,hvL⟩ := mem_closure_iff_nhds.mp hl.1 _ (Filter.inter_mem hU hNear)
  refine ⟨v,hv.1,hvL,?_⟩
  rintro ⟨x,hx,he⟩
  exact hv.2 ⟨x,(show r < ‖x‖ from hx).le,he⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_separated_boundary_compact_from_truncated_cut

