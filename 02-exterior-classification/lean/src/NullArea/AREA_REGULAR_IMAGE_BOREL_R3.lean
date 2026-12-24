import NULL_AREA_REGULAR_BRANCH_R2
import NULL_AREA_DISJOINT_BOREL_R3

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- The base image of a Borel piece in a regular inverse branch is
Borel, using only the actual inverse on its open target. -/
theorem nullArea_regular_image_borel (e : OpenPartialHomeomorph E F)
    {D : Set E} (hD : MeasurableSet D) (hsub : D ⊆ e.source) :
    MeasurableSet (e '' D) := by
  classical
  by_cases h0 : D.Nonempty
  · obtain ⟨d,hd⟩ := h0
    let g := e.target.piecewise e.symm (fun _ => d)
    have hg : Measurable g := e.continuousOn_symm.measurable_piecewise
      continuous_const.continuousOn e.open_target.measurableSet
    have he : e '' D = e.target ∩ g ⁻¹' D := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        refine ⟨e.map_source (hsub hx),?_⟩
        change g (e x) ∈ D
        simpa [g,e.map_source (hsub hx),e.left_inv (hsub hx)] using hx
      · rintro ⟨hy,hyD⟩
        have hh : e.symm y ∈ D := by
          change g y ∈ D at hyD
          simpa [g,hy] using hyD
        exact ⟨e.symm y,hh,e.right_inv hy⟩
    exact he.symm ▸ e.open_target.measurableSet.inter (hD.preimage hg)
  · have he : D = ∅ := Set.not_nonempty_iff_eq_empty.mp h0
    simp [he]

omit [TopologicalSpace E] [TopologicalSpace F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] in
/-- Restricting an injective physical projection to its Borel pieces
keeps their images disjoint, independently of inverse-chart selection. -/
theorem nullArea_regular_images_disjoint {f : E → F} {D : ℕ → Set E} {A : Set E}
    (hD : Pairwise (Disjoint on D)) (hsub : ∀ n, D n ⊆ A) (hi : InjOn f A) :
    Pairwise (Disjoint on fun n => f '' D n) := by
  intro i j hij
  apply disjoint_left.mpr
  intro y
  rintro ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
  have hEq := hi (hsub j hb) (hsub i ha) he
  exact disjoint_left.mp (hD hij) ha (hEq ▸ hb)

end EMClassification
#print axioms EMClassification.nullArea_regular_image_borel
#print axioms EMClassification.nullArea_regular_images_disjoint
