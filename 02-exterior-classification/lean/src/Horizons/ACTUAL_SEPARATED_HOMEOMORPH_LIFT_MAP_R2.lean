import TOD6_HORIZON_ACTUAL_SEPARATED_HOMEOMORPH_IMAGE_SIDE_FILTER_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

def OriginalLocalExteriorBranchPair.mapHomeomorph
    {E : Set X} {p : X} (B : OriginalLocalExteriorBranchPair E p)
    (f : X ≃ₜ X) (hE : f '' E = E) : OriginalLocalExteriorBranchPair E (f p) where
  pos := f '' B.pos
  neg := f '' B.neg
  window := f '' B.window
  window_nhds := original_actual_homeomorph_image_mem_nhds f p B.window B.window_nhds
  pos_open := f.isOpenMap _ B.pos_open
  neg_open := f.isOpenMap _ B.neg_open
  disjoint_sides := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact (disjoint_left.mp B.disjoint_sides) hx (f.injective hyx ▸ hy)
  pos_in := fun _ ⟨x,hx,hfx⟩ => hE ▸ ⟨x,B.pos_in hx,hfx⟩
  neg_in := fun _ ⟨x,hx,hfx⟩ => hE ▸ ⟨x,B.neg_in hx,hfx⟩
  cover := by
    rintro _ ⟨hfx,⟨x,hx,rfl⟩⟩
    have hfx' : f x ∈ f '' E := hE.symm ▸ hfx
    obtain ⟨y,hy,hyx⟩ := hfx'
    have hxE : x ∈ E := f.injective hyx ▸ hy
    rcases B.cover ⟨hxE,hx⟩ with h|h
    · exact Or.inl ⟨x,h,rfl⟩
    · exact Or.inr ⟨x,h,rfl⟩
  pos_cofinal := original_actual_homeomorph_carries_preconnected_refinement f p B.pos B.pos_cofinal
  neg_cofinal := original_actual_homeomorph_carries_preconnected_refinement f p B.neg B.neg_cofinal

def originalActualExteriorLiftHomeomorphMap
    (E : Set X) (f : X ≃ₜ X) (hE : f '' E = E)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels E)) :
    OriginalExteriorSideGerm (originalExteriorSideLabels E) where
  point := f l.point
  germ := Filter.map f l.germ
  actual := by
    obtain ⟨C,⟨B,hB⟩,hC,hG⟩ := l.actual
    refine ⟨f '' C,⟨B.mapHomeomorph f hE,?_⟩,
      original_actual_homeomorph_sends_side_to_ambient_closure f l.point C hC,?_⟩
    · rcases hB with h|h
      · exact Or.inl (congrArg (Set.image f) h)
      · exact Or.inr (congrArg (Set.image f) h)
    · rw [hG]
      exact original_actual_homeomorph_map_side_filter f l.point C

theorem original_actual_exterior_lift_homeomorph_map_continuous
    (E : Set X) (f : X ≃ₜ X) (hE : f '' E = E) :
    Continuous (originalActualExteriorLiftHomeomorphMap E f hE) := by
  change @Continuous (OriginalExteriorSideGerm (originalExteriorSideLabels E))
    (OriginalExteriorSideGerm (originalExteriorSideLabels E)) _
    (TopologicalSpace.generateFrom (OriginalExteriorSideGerm.subbasis (originalExteriorSideLabels E)))
    (originalActualExteriorLiftHomeomorphMap E f hE)
  rw [continuous_generateFrom_iff]
  intro W hW
  rcases hW with ⟨U,hU,rfl⟩|⟨U,hU,rfl⟩
  · exact OriginalExteriorSideGerm.isOpen_base _ (hU.preimage f.continuous)
  · exact OriginalExteriorSideGerm.isOpen_germ _ (hU.preimage f.continuous)

end
end EMClassification
#print axioms EMClassification.OriginalLocalExteriorBranchPair.mapHomeomorph
#print axioms EMClassification.originalActualExteriorLiftHomeomorphMap
#print axioms EMClassification.original_actual_exterior_lift_homeomorph_map_continuous