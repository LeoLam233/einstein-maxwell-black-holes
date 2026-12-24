import DOC_ACTUAL_AF_CLOSED_TAIL_TRANSFER
import DOC_ACTUAL_LOCAL_CUT_COMPACT_QUAD_BOUND_R4
import DOC_ACTUAL_LOCAL_CUT_BOUNDED_PATHS
import DOC_ACTUAL_FIXED_END_CYLINDER_R2

open Set
open scoped Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Far closed tails in the original cut and their whole stationary
tubes in the actual exterior are closed, with one tail threshold. -/
theorem ClassificationInput.actualAFClosedTails_andStationaryTubes
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) :
    ∃ R₁ : ℝ, H.R ≤ R₁ ∧ ∀ R₂ ≥ R₁,
      let T := H.selectedEnd.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖}
      let A : Set H.outside := Subtype.val ⁻¹' (H.cut.inclusion '' T)
      IsClosed T ∧ IsClosed A ∧
        IsClosed {z : H.outside | ∃ t : ℝ, ∃ y ∈ A,
          stationaryRestriction H.flow H.outside H.outside_stationary t y = z} := by
  obtain ⟨R₁,hR₁,hclosed⟩ := H.actualAFClosedTails_of_localPhysicalPaths (by
    intro p
    obtain ⟨ρ,C,hρ,hC,hB,hQ⟩ := H.actualLocalCut_compactQuadBound p
    exact H.actualLocalCut_paths_of_quadBound p ρ C hρ hC hB hQ)
  refine ⟨R₁,hR₁,?_⟩
  intro R₂ hR₂
  let T := H.selectedEnd.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖}
  let A : Set H.outside := Subtype.val ⁻¹' (H.cut.inclusion '' T)
  have hT : IsClosed T := hclosed R₂ hR₂
  have hA : IsClosed A := H.actualCutClosedImage_closedInOutside T hT
  have hAcut : A ⊆ H.cutInExterior := by
    rintro z ⟨s,_,hs⟩
    exact ⟨s,hs⟩
  exact ⟨hT,hA,H.actualStationaryTube_closed_of_fixedEndBracket x hx A hA hAcut⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualAFClosedTails_andStationaryTubes
