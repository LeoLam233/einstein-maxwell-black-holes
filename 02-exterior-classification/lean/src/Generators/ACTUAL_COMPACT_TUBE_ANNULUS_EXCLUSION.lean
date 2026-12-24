import TOD6_HORIZON_GENERATOR_ACTUAL_SECTION_RELATIVELY_CLOSED
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2
import DOC_ACTUAL_PROPER_FREE_ACTION_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- C30R's forbidden whole upper annulus. Openness is only relative
to the actual DOC; the genuine original section need not be closed
in the full ambient spacetime. The input centers are all limiting
original frame data, not just points on a chosen parameterized orbit. -/
theorem ClassificationInput.original_compact_tube_annulus_exclusion
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    {P E : Type*} [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup E]
    (rr : ℝ) (Ψ : E × (P × Icc (rr/2) rr) → M)
    (hC : ∀ p : P × Icc (rr/2) rr, ContinuousAt Ψ (0,p))
    (hIn : ∀ p : P × Icc (rr/2) rr, Ψ (0,p) ∈ H.outside)
    (hNo : ∀ p : P × Icc (rr/2) rr,
      Ψ (0,p) ∉ Subtype.val '' H.actualExteriorSectionComponent x) :
    ∃ ε > (0:ℝ), ∀ b : E, ‖b‖ < ε → ∀ p : P × Icc (rr/2) rr,
      Ψ (b,p) ∈ H.outside ∧ Ψ (b,p) ∉ Subtype.val '' H.actualExteriorSectionComponent x := by
  let C := H.actualExteriorSectionComponent x
  let W := (Subtype.val : H.outside → M) '' Cᶜ
  have hW : IsOpen W :=
    H.actualOutside_isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (H.actualExteriorSectionComponent_isClosed x).isOpen_compl
  let G := {q | Ψ q ∈ W}
  have h₀ (p : P × Icc (rr/2) rr) : ((0:E),p) ∈ interior G := by
    rw [mem_interior_iff_mem_nhds]
    apply (hC p).preimage_mem_nhds
    exact hW.mem_nhds ⟨⟨Ψ (0,p),hIn p⟩,fun h => hNo p ⟨_,h,rfl⟩,rfl⟩
  let _ : CompactSpace (Icc (rr/2) rr) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨δ,hδ,hGood⟩ :=
    horizon_generator_compact_frame_common_open_radius (interior G) isOpen_interior h₀
  refine ⟨δ,hδ,?_⟩
  intro b hb p
  obtain ⟨z,hz,hr⟩ := interior_subset (hGood b hb p)
  rw [← hr]
  refine ⟨z.property,?_⟩
  rintro ⟨y,hy,hEq⟩
  have he : y = z := Subtype.ext hEq
  exact hz (he ▸ hy)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_compact_tube_annulus_exclusion